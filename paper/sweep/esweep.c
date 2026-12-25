/* A fourth, separate sweep of the cube-root-of-6 rounding map.
 *
 *   T(n) = n/2 (n even);  T(n) = nearest integer to n * 6^(1/3) (n odd),
 *   exactly the m with (2m-1)^3 < 48 n^3 < (2m+1)^3.
 *
 * Values below 2^63 use a two-limb fixed-point beta; larger values use mpn
 * arithmetic on stack arrays with beta truncated to 64(L+1)-1 fractional
 * bits.  In both tiers the rounding is accepted only when the fractional
 * field proves that the truncation error cannot change it; otherwise the
 * step is redone with the exact cube test.
 *
 *   esweep sweep LO HI [SECONDS]   odd starts in [LO, HI], each followed
 *                                  until the first value below the start
 *   esweep one N                   follow N (decimal, any size) to 1
 *   esweep list < file             "tag N" per line, each followed to 1
 */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

#define MAXL 400                 /* limbs: values up to 25,600 bits */
#define M63 0x7fffffffffffffffULL

static u64 BH, BL;               /* floor(beta 2^127) = BH 2^64 + BL */
static mp_limb_t *BT[MAXL + 2];  /* BT[L] = floor(beta 2^(64(L+1)-1)) */
static u64 n_exact = 0;          /* steps redone with the cube test */

static void init_small(void)
{
    mpz_t t;
    mpz_init_set_ui(t, 6);
    mpz_mul_2exp(t, t, 3 * 127);
    mpz_root(t, t, 3);
    BL = mpz_getlimbn(t, 0);
    BH = mpz_getlimbn(t, 1);
    mpz_clear(t);
}

static void need_bt(size_t L)
{
    mpz_t t;
    if (L > MAXL) {
        fprintf(stderr, "value exceeds %d limbs\n", MAXL);
        exit(2);
    }
    if (BT[L])
        return;
    mpz_init_set_ui(t, 6);
    mpz_mul_2exp(t, t, 3 * (64 * (L + 1) - 1));
    mpz_root(t, t, 3);
    if (mpz_size(t) != L + 1) {
        fprintf(stderr, "beta table size\n");
        exit(2);
    }
    BT[L] = malloc((L + 1) * sizeof(mp_limb_t));
    memcpy(BT[L], mpz_limbs_read(t), (L + 1) * sizeof(mp_limb_t));
    mpz_clear(t);
}

/* exact odd step on limbs: a (L limbs) -> nearest integer to a beta */
static size_t exact_step(mp_limb_t *a, size_t L)
{
    mpz_t n, t;
    size_t k;
    mpz_init(n);
    mpz_init(t);
    mpz_import(n, L, -1, sizeof(mp_limb_t), 0, 0, a);
    mpz_pow_ui(t, n, 3);
    mpz_mul_ui(t, t, 48);
    mpz_root(t, t, 3);
    mpz_add_ui(t, t, 1);
    mpz_fdiv_q_2exp(t, t, 1);
    mpz_export(a, &k, -1, sizeof(mp_limb_t), 0, 0, t);
    mpz_clear(n);
    mpz_clear(t);
    n_exact++;
    return k;
}

typedef struct {
    u64 steps, odd;
    int big;            /* left the 63-bit range */
    int status;         /* 0 dropped below s, 1 returned to s, 2 step cap */
    u64 maxrun;         /* longest block of consecutive odd steps */
    size_t peakbits;    /* bit length of the largest value met */
} res_t;

static mp_limb_t A[MAXL + 4], P[2 * MAXL + 8];
static mp_limb_t PEAK[MAXL + 4];
static size_t peakL = 0;
static u64 peak_start = 0;
static u64 step_cap = 2000000000ULL;

static inline size_t bits_of(const mp_limb_t *a, size_t L)
{
    return 64 * L - __builtin_clzll(a[L - 1]);
}

static inline void note_peak(const mp_limb_t *a, size_t L, u64 s)
{
    if (L > peakL || (L == peakL && mpn_cmp(a, PEAK, L) > 0)) {
        memcpy(PEAK, a, L * sizeof(mp_limb_t));
        peakL = L;
        peak_start = s;
    }
}

/* Follow the value in A (L limbs) until the first value below s.
 * With s = 2 this follows the orbit to 1. */
static res_t follow(size_t L, u64 s, int track_peak)
{
    res_t r = {0, 0, 0, 0, 0, 0};
    u64 n = 0, run = 0;
    int sbits = 64 - __builtin_clzll(s);

    if (track_peak)
        note_peak(A, L, s);
    for (;;) {
        /* ---- small tier: value fits 63 bits ---- */
        if (L == 1 && !(A[0] >> 63)) {
            n = A[0];
            for (;;) {
                if (n & 1) {
                    u128 S = (u128)n * BH + (u64)(((u128)n * BL) >> 64);
                    u64 v, frac;
                    S += (u128)1 << 62;
                    v = (u64)(S >> 63);
                    frac = (u64)S & M63;
                    if (frac >= M63 - 2) {
                        A[0] = n;
                        exact_step(A, 1);
                        v = A[0];
                    }
                    r.steps++;
                    r.odd++;
                    run++;
                    if (run > r.maxrun)
                        r.maxrun = run;
                    n = v;
                    if (n >> 63)
                        break;
                } else {
                    int tz = __builtin_ctzll(n);
                    u64 m = n >> tz;
                    run = 0;
                    if (m < s) {
                        int t = 1;
                        while ((n >> t) >= s)
                            t++;
                        r.steps += t;
                        return r;
                    }
                    r.steps += tz;
                    n = m;
                    if (n == s) {
                        r.status = 1;
                        return r;
                    }
                }
                if (r.steps > step_cap) {
                    r.status = 2;
                    return r;
                }
            }
            A[0] = n;
            L = 1;
            r.big = 1;
            if (track_peak)
                note_peak(A, L, s);
            if (r.peakbits < 64)
                r.peakbits = 64;
        }
        /* ---- big tier ---- */
        if (A[0] & 1) {
            size_t i;
            need_bt(L);
            mpn_mul(P, BT[L], L + 1, A, L);       /* 2L+1 limbs */
            mpn_add_1(P + L, P + L, L + 1, (mp_limb_t)1 << 62);
            if ((P[L] & M63) == M63) {
                L = exact_step(A, L);
            } else {
                for (i = 0; i < L; i++)
                    A[i] = (P[L + i] >> 63) | (P[L + i + 1] << 1);
                A[L] = P[2 * L] >> 63;
                if (A[L])
                    L++;
            }
            r.steps++;
            r.odd++;
            run++;
            if (run > r.maxrun)
                r.maxrun = run;
            {
                size_t b = bits_of(A, L);
                if (b > r.peakbits)
                    r.peakbits = b;
            }
            if (track_peak)
                note_peak(A, L, s);
        } else {
            mp_bitcnt_t tz = mpn_scan1(A, 0);
            size_t b = bits_of(A, L);
            run = 0;
            if (b - tz <= (size_t)sbits) {
                /* odd part may be below s: find the first drop */
                mp_bitcnt_t t = b > (size_t)sbits ? b - sbits : 1;
                size_t w = t / 64, sh = t % 64;
                u64 q = A[w] >> sh;
                if (sh && w + 1 < L)
                    q |= A[w + 1] << (64 - sh);
                /* q = value >> t, which has at most sbits bits */
                if (q >= s)
                    t++;
                if (t <= tz) {
                    r.steps += t;
                    return r;
                }
            }
            {
                size_t w = tz / 64, sh = tz % 64;
                if (sh)
                    mpn_rshift(A, A + w, L - w, sh);
                else
                    memmove(A, A + w, (L - w) * sizeof(mp_limb_t));
                L -= w;
                while (L > 1 && A[L - 1] == 0)
                    L--;
            }
            r.steps += tz;
            if (L == 1 && A[0] == s) {
                r.status = 1;
                return r;
            }
        }
        if (r.steps > step_cap) {
            r.status = 2;
            return r;
        }
    }
}

static void print_peak(void)
{
    mpz_t t;
    mpz_init(t);
    mpz_import(t, peakL, -1, sizeof(mp_limb_t), 0, 0, PEAK);
    gmp_printf("peak %Zd (%zu digits, %zu bits) at start %llu\n", t,
               mpz_sizeinbase(t, 10), mpz_sizeinbase(t, 2),
               (unsigned long long)peak_start);
    mpz_clear(t);
}

static int do_sweep(u64 lo, u64 hi, double seconds)
{
    u64 starts = 0, steps = 0, odds = 0, bigs = 0, cycles = 0, unres = 0;
    u64 maxsteps = 0, maxsteps_start = 0, last = 0;
    u64 maxrun = 0, maxrun_start = 0;
    time_t t0 = time(NULL);
    if (!(lo & 1))
        lo++;
    if (lo < 3)
        lo = 3;
    for (u64 s = lo; s <= hi; s += 2) {
        res_t r;
        A[0] = s;
        r = follow(1, s, 1);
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
        if (r.maxrun > maxrun) {
            maxrun = r.maxrun;
            maxrun_start = s;
        }
        if ((starts & 0xffff) == 0 && difftime(time(NULL), t0) > seconds)
            break;
    }
    printf("sweep odd starts %llu..%llu (asked to %llu)%s\n",
           (unsigned long long)lo, (unsigned long long)last,
           (unsigned long long)hi, last + 2 > hi ? " COMPLETE" : " PARTIAL");
    printf("starts %llu steps %llu odd_steps %llu left_63_bits %llu\n",
           (unsigned long long)starts, (unsigned long long)steps,
           (unsigned long long)odds, (unsigned long long)bigs);
    printf("cycles_through_start %llu unresolved %llu exact_steps %llu\n",
           (unsigned long long)cycles, (unsigned long long)unres,
           (unsigned long long)n_exact);
    printf("longest_run %llu steps at start %llu\n",
           (unsigned long long)maxsteps, (unsigned long long)maxsteps_start);
    printf("longest_odd_block %llu in the orbit of start %llu\n",
           (unsigned long long)maxrun, (unsigned long long)maxrun_start);
    print_peak();
    printf("seconds %.0f\n", difftime(time(NULL), t0));
    return 0;
}

static void load(const char *dec, size_t *L)
{
    mpz_t t;
    size_t k;
    mpz_init_set_str(t, dec, 10);
    if (mpz_sgn(t) <= 0 || mpz_size(t) > MAXL) {
        fprintf(stderr, "bad start\n");
        exit(2);
    }
    mpz_export(A, &k, -1, sizeof(mp_limb_t), 0, 0, t);
    *L = k;
    mpz_clear(t);
}

static void one(const char *tag, const char *dec)
{
    size_t L, b0;
    res_t r = {0, 0, 0, 0, 0, 0};
    load(dec, &L);
    b0 = bits_of(A, L);
    if (!(L == 1 && A[0] == 1))
        r = follow(L, 2, 0);
    printf("%s bits %zu steps %llu odd %llu longest_odd_block %llu "
           "peakbits %zu status %s\n", tag, b0,
           (unsigned long long)r.steps, (unsigned long long)r.odd,
           (unsigned long long)r.maxrun,
           r.peakbits > b0 ? r.peakbits : b0,
           r.status == 0 ? "reached1" : "UNRESOLVED");
}

int main(int argc, char **argv)
{
    init_small();
    if (argc >= 4 && !strcmp(argv[1], "sweep"))
        return do_sweep(strtoull(argv[2], 0, 10), strtoull(argv[3], 0, 10),
                        argc >= 5 ? atof(argv[4]) : 560.0);
    if (argc >= 3 && !strcmp(argv[1], "one")) {
        one("one", argv[2]);
        printf("exact_steps %llu\n", (unsigned long long)n_exact);
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "list")) {
        char *line = NULL;
        size_t cap = 0;
        ssize_t len;
        u64 k = 0;
        while ((len = getline(&line, &cap, stdin)) > 0) {
            char *sp;
            while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r'))
                line[--len] = 0;
            sp = strchr(line, ' ');
            if (!sp)
                continue;
            *sp = 0;
            one(line, sp + 1);
            k++;
        }
        printf("# list done: %llu starts, exact_steps %llu\n",
               (unsigned long long)k, (unsigned long long)n_exact);
        return 0;
    }
    fprintf(stderr, "usage: esweep sweep LO HI [SEC] | one N | list\n");
    return 1;
}
