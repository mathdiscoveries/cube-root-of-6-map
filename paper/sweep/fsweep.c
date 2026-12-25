/* A second, separate sweep of the cube-root-of-6 rounding map.
 *
 *   T(n) = n/2 (n even);  T(n) = nearest integer to n * 6^(1/3) (n odd).
 *
 * Every odd step is either certified from a truncated fixed-point value of
 * beta = 6^(1/3) (the fractional part of n*beta + 1/2 is provably away from
 * a carry) or recomputed exactly as (floor(cbrt(48 n^3)) + 1) / 2.
 *
 * Modes
 *   fsweep sweep LO HI [SECONDS]   odd starts in [LO, HI], each followed
 *                                  until a value below the start appears
 *   fsweep list [CAP]  < starts    decimal starts on stdin, each followed
 *                                  to 1; one line of statistics per start
 */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

#define JMAX 8192
#define TOP63 0x7fffffffffffffffULL

static u64 BH, BL;          /* floor(beta * 2^127) = BH * 2^64 + BL */
static mpz_t *Btab[JMAX];   /* Btab[j] = floor(beta * 2^(64 j - 1)) */
static mpz_t *Htab[JMAX];   /* Htab[j] = 2^(64 j - 2)               */
static u64 n_fallback = 0;
static u64 step_cap = 400000000ULL;

static void init_beta(void)
{
    mpz_t t;
    mpz_init(t);
    mpz_set_ui(t, 6);
    mpz_mul_2exp(t, t, 3 * 127);
    mpz_root(t, t, 3);
    BL = mpz_getlimbn(t, 0);
    BH = mpz_getlimbn(t, 1);
    mpz_clear(t);
}

static void need_tab(size_t j)
{
    if (j >= JMAX) {
        fprintf(stderr, "value too large for the table\n");
        exit(2);
    }
    if (Btab[j])
        return;
    Btab[j] = malloc(sizeof(mpz_t));
    Htab[j] = malloc(sizeof(mpz_t));
    mpz_init(*Btab[j]);
    mpz_init(*Htab[j]);
    mpz_set_ui(*Btab[j], 6);
    mpz_mul_2exp(*Btab[j], *Btab[j], 3 * (64 * j - 1));
    mpz_root(*Btab[j], *Btab[j], 3);
    mpz_set_ui(*Htab[j], 1);
    mpz_mul_2exp(*Htab[j], *Htab[j], 64 * j - 2);
}

/* exact: the m with (2m-1)^3 < 48 n^3 < (2m+1)^3 */
static void exact_round(mpz_t r, const mpz_t n)
{
    mpz_t t;
    mpz_init(t);
    mpz_pow_ui(t, n, 3);
    mpz_mul_ui(t, t, 48);
    mpz_root(t, t, 3);
    mpz_add_ui(t, t, 1);
    mpz_fdiv_q_2exp(r, t, 1);
    mpz_clear(t);
}

/* odd step for n < 2^63; returns 1 when the fixed-point value certifies */
static inline int odd_u64(u64 n, u64 *out)
{
    u128 hi = (u128)n * BH, lo = (u128)n * BL;
    u128 S = hi + (u64)(lo >> 64);      /* floor(n B / 2^64) */
    S += ((u128)1 << 62);               /* + 1/2 at scale 2^63 */
    *out = (u64)(S >> 63);
    return ((u64)S & TOP63) < TOP63 - 1;
}

static void odd_mpz(mpz_t n, mpz_t tmp)
{
    size_t j = mpz_size(n) + 2;
    need_tab(j);
    mpz_mul(tmp, n, *Btab[j]);
    mpz_add(tmp, tmp, *Htab[j]);
    if ((mpz_getlimbn(tmp, j - 1) & TOP63) != TOP63) {
        mpz_fdiv_q_2exp(n, tmp, 64 * j - 1);
    } else {
        n_fallback++;
        exact_round(tmp, n);
        mpz_set(n, tmp);
    }
}

typedef struct {
    u64 steps, odd;
    int big;        /* 1 if the orbit left the 63-bit range */
    int status;     /* 0 dropped below s, 1 returned to s (cycle), 2 cap */
    size_t peakbits;
} res_t;

static mpz_t N, M, TMP, GPEAK;
static u64 gpeak_start = 0;
static int track_gpeak = 0;

/* follow the orbit of N (any size) until a value below s appears */
static res_t run(u64 s, int start_is_s)
{
    res_t r = {0, 0, 0, 0, 0};
    u64 n = 0;
    u64 startv = start_is_s ? s : 0;

    if (mpz_sizeinbase(N, 2) <= 63 && mpz_odd_p(N)) {
        n = mpz_get_ui(N);
        goto small;
    }
big:
    r.big = 1;
    for (;;) {
        if (mpz_even_p(N)) {
            mp_bitcnt_t tz = mpz_scan1(N, 0);
            mpz_fdiv_q_2exp(M, N, tz);
            if (mpz_cmp_ui(M, s) < 0) {
                size_t bn = mpz_sizeinbase(N, 2);
                size_t bs = 64 - __builtin_clzll(s);
                mp_bitcnt_t t = bn > bs + 1 ? bn - bs - 1 : 1;
                for (;; t++) {
                    mpz_fdiv_q_2exp(M, N, t);
                    if (mpz_cmp_ui(M, s) < 0)
                        break;
                }
                r.steps += t;
                return r;
            }
            r.steps += tz;
            mpz_swap(N, M);
            if (mpz_sizeinbase(N, 2) <= 63) {
                n = mpz_get_ui(N);
                if (startv && n == startv) {
                    r.status = 1;
                    return r;
                }
                goto small;
            }
        }
        odd_mpz(N, TMP);
        r.steps++;
        r.odd++;
        {
            size_t b = mpz_sizeinbase(N, 2);
            if (b > r.peakbits)
                r.peakbits = b;
            if (track_gpeak && b >= mpz_sizeinbase(GPEAK, 2) &&
                mpz_cmp(N, GPEAK) > 0) {
                mpz_set(GPEAK, N);
                gpeak_start = s;
            }
        }
        if (r.steps > step_cap) {
            r.status = 2;
            return r;
        }
    }
small:
    /* n odd, s <= n < 2^63 */
    for (;;) {
        u64 v;
        if (!odd_u64(n, &v)) {
            n_fallback++;
            mpz_set_ui(N, n);
            exact_round(TMP, N);
            if (mpz_sizeinbase(TMP, 2) > 64) {
                fprintf(stderr, "impossible size\n");
                exit(3);
            }
            v = mpz_get_ui(TMP);
        }
        r.steps++;
        r.odd++;
        if (v >> 63) {
            mpz_set_ui(N, v);
            {
                size_t b = 64;
                if (b > r.peakbits)
                    r.peakbits = b;
                if (track_gpeak && mpz_cmp(N, GPEAK) > 0) {
                    mpz_set(GPEAK, N);
                    gpeak_start = s;
                }
            }
            goto big;
        }
        if (!(v & 1)) {
            int tz = __builtin_ctzll(v);
            u64 m = v >> tz;
            if (m < s) {
                int t = 1;
                while ((v >> t) >= s)
                    t++;
                r.steps += t;
                return r;
            }
            r.steps += tz;
            v = m;
        }
        n = v;
        if (startv && n == startv) {
            r.status = 1;
            return r;
        }
        if (r.steps > step_cap) {
            r.status = 2;
            mpz_set_ui(N, n);
            return r;
        }
    }
}

static int do_sweep(u64 lo, u64 hi, double seconds)
{
    u64 starts = 0, steps = 0, odds = 0, bigs = 0, cycles = 0, unres = 0;
    u64 maxsteps = 0, maxsteps_start = 0, last = 0;
    time_t t0 = time(NULL);
    if (!(lo & 1))
        lo++;
    if (lo < 3)
        lo = 3;
    track_gpeak = 1;
    mpz_set_ui(GPEAK, 0);
    for (u64 s = lo; s <= hi; s += 2) {
        mpz_set_ui(N, s);
        res_t r = run(s, 1);
        starts++;
        steps += r.steps;
        odds += r.odd;
        bigs += r.big;
        last = s;
        if (r.status == 1) {
            cycles++;
            printf("CYCLE through start %llu, length %llu\n",
                   (unsigned long long)s, (unsigned long long)r.steps);
        } else if (r.status == 2) {
            unres++;
            printf("UNRESOLVED start %llu after %llu steps\n",
                   (unsigned long long)s, (unsigned long long)r.steps);
        }
        if (r.steps > maxsteps) {
            maxsteps = r.steps;
            maxsteps_start = s;
        }
        if ((starts & 0xffff) == 0 && difftime(time(NULL), t0) > seconds)
            break;
    }
    printf("sweep odd starts %llu..%llu (asked to %llu)%s\n",
           (unsigned long long)lo, (unsigned long long)last,
           (unsigned long long)hi, last + 2 > hi ? " COMPLETE" : " PARTIAL");
    printf("starts %llu steps %llu odd_steps %llu passed_2^63 %llu\n",
           (unsigned long long)starts, (unsigned long long)steps,
           (unsigned long long)odds, (unsigned long long)bigs);
    printf("cycles_through_start %llu unresolved %llu exact_fallbacks %llu\n",
           (unsigned long long)cycles, (unsigned long long)unres,
           (unsigned long long)n_fallback);
    printf("longest_run %llu steps at start %llu\n",
           (unsigned long long)maxsteps, (unsigned long long)maxsteps_start);
    gmp_printf("peak %Zd (%zu digits, %zu bits) at start %llu\n", GPEAK,
               mpz_sizeinbase(GPEAK, 10), mpz_sizeinbase(GPEAK, 2),
               (unsigned long long)gpeak_start);
    printf("seconds %.0f\n", difftime(time(NULL), t0));
    return 0;
}

static int do_list(void)
{
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    u64 k = 0;
    while ((len = getline(&line, &cap, stdin)) > 0) {
        char *p = line, *tag = line;
        /* optional "tag<space>number" */
        char *sp = strchr(line, ' ');
        if (sp) {
            *sp = 0;
            p = sp + 1;
        } else {
            tag = "-";
        }
        while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r'))
            line[--len] = 0;
        if (mpz_set_str(N, p, 10) != 0 || mpz_sgn(N) <= 0)
            continue;
        size_t b0 = mpz_sizeinbase(N, 2);
        double l0;
        long e;
        l0 = mpz_get_d_2exp(&e, N);
        res_t r = {0, 0, 0, 0, 0};
        if (mpz_cmp_ui(N, 1) != 0)
            r = run(2, 0);
        k++;
        printf("%s bits %zu log2 %.3f steps %llu odd %llu peakbits %zu "
               "status %s\n",
               tag, b0, (double)e + __builtin_log2(l0),
               (unsigned long long)r.steps, (unsigned long long)r.odd,
               r.peakbits > b0 ? r.peakbits : b0,
               r.status == 0 ? "reached1" : "UNRESOLVED");
    }
    printf("# list done: %llu starts, exact_fallbacks %llu\n",
           (unsigned long long)k, (unsigned long long)n_fallback);
    return 0;
}

int main(int argc, char **argv)
{
    init_beta();
    mpz_inits(N, M, TMP, GPEAK, NULL);
    if (argc >= 4 && !strcmp(argv[1], "sweep")) {
        double sec = argc >= 5 ? atof(argv[4]) : 560.0;
        return do_sweep(strtoull(argv[2], 0, 10), strtoull(argv[3], 0, 10),
                        sec);
    }
    if (argc >= 2 && !strcmp(argv[1], "list")) {
        if (argc >= 3)
            step_cap = strtoull(argv[2], 0, 10);
        return do_list();
    }
    fprintf(stderr, "usage: fsweep sweep LO HI [SECONDS] | fsweep list [CAP]\n");
    return 1;
}
