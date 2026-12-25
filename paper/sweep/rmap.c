/* A fifth, separate exact map, written from the statement only.
 *
 * T(n) = n/2 for even n; for odd n, T(n) = the integer nearest n*6^(1/3),
 * i.e. the m with (2m-1)^3 < 48 n^3 < (2m+1)^3 (48 n^3 is never a cube).
 *
 * Small path (n < 2^40): guess m from a double, then fix it with the exact
 * 128-bit cube test.  Large path: GMP, r = floor(cbrt(48 n^3)), m = (r+1)>>1.
 *
 * Modes:
 *   rmap sweep LO HI      every odd start in [LO, HI] followed until it drops
 *                         below itself; totals and records
 *   rmap runs B           exact odd-run histogram for odd n < 2^B, cumulative
 *                         at every 2^b, b <= B
 *   rmap follow N...      follow starts (decimal) to 1; steps, odd steps,
 *                         first run, longest odd block, peak bits
 */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
#define SMALL_LIM (((uint64_t)1) << 40)
static const double BETA = 1.8171205928321396588912117563272605024282104631412;

static uint64_t odd_small(uint64_t n) {
  uint64_t m = (uint64_t)((double)n * BETA + 0.5);
  u128 t = (u128)n * n * n * 48;
  for (;;) {
    u128 lo = 2 * (u128)m - 1, hi = 2 * (u128)m + 1;
    if (lo * lo * lo >= t) m--;
    else if (hi * hi * hi <= t) m++;
    else return m;
  }
}

static mpz_t gt, gr;
static void odd_big(mpz_t n) { /* n <- T(n), n odd */
  mpz_mul(gt, n, n);
  mpz_mul(gt, gt, n);
  mpz_mul_ui(gt, gt, 48);
  mpz_root(gr, gt, 3);
  mpz_add_ui(gr, gr, 1);
  mpz_fdiv_q_2exp(n, gr, 1);
}

/* value held either as uint64 (small) or mpz (big) */
typedef struct {
  int big;
  uint64_t s;
  mpz_t z;
} val;

static void v_norm(val *v) {
  if (v->big && mpz_sizeinbase(v->z, 2) <= 40) {
    v->s = mpz_get_ui(v->z);
    v->big = 0;
  } else if (!v->big && v->s >= SMALL_LIM) {
    mpz_set_ui(v->z, v->s);
    v->big = 1;
  }
}
static int v_odd(val *v) { return v->big ? mpz_odd_p(v->z) : (int)(v->s & 1); }
static void v_step(val *v) {
  if (v->big) {
    if (mpz_odd_p(v->z)) odd_big(v->z);
    else mpz_fdiv_q_2exp(v->z, v->z, 1);
  } else {
    if (v->s & 1) v->s = odd_small(v->s);
    else v->s >>= 1;
  }
  v_norm(v);
}
static size_t v_bits(val *v) {
  if (v->big) return mpz_sizeinbase(v->z, 2);
  return v->s ? 64 - __builtin_clzll(v->s) : 0;
}

static int sweep(uint64_t lo, uint64_t hi) {
  val v;
  mpz_init(v.z);
  if (!(lo & 1)) lo++;
  uint64_t starts = 0, steps = 0, odds = 0, left63 = 0, cycles = 0,
           unres = 0;
  uint64_t rec_steps = 0, rec_steps_at = 0, rec_blk = 0, rec_blk_at = 0;
  size_t rec_peak = 0;
  uint64_t rec_peak_at = 0;
  const uint64_t CAP = 100000000ULL;
  time_t t0 = time(0);
  for (uint64_t s = lo; s <= hi; s += 2) {
    v.big = 0;
    v.s = s;
    uint64_t k = 0, blk = 0, maxblk = 0;
    size_t peak = v_bits(&v);
    for (;;) {
      int o = v_odd(&v);
      if (o) {
        odds++;
        blk++;
        if (blk > maxblk) maxblk = blk;
      } else blk = 0;
      v_step(&v);
      k++;
      if (!v.big) {
        if (v.s < s) break;
        if (v.s == s) { cycles++; break; }
      } else {
        size_t b = mpz_sizeinbase(v.z, 2);
        if (b > peak) peak = b;
      }
      if (!v.big) { size_t b = v_bits(&v); if (b > peak) peak = b; }
      if (k >= CAP) { unres++; break; }
    }
    starts++;
    steps += k;
    if (peak > 63) left63++;
    if (k > rec_steps) { rec_steps = k; rec_steps_at = s; }
    if (maxblk > rec_blk) { rec_blk = maxblk; rec_blk_at = s; }
    if (peak > rec_peak) { rec_peak = peak; rec_peak_at = s; }
  }
  printf("sweep %llu..%llu starts %llu steps %llu odd_steps %llu "
         "left63 %llu cycles %llu unresolved %llu\n",
         (unsigned long long)lo, (unsigned long long)hi,
         (unsigned long long)starts, (unsigned long long)steps,
         (unsigned long long)odds, (unsigned long long)left63,
         (unsigned long long)cycles, (unsigned long long)unres);
  printf("  longest drop %llu steps at %llu; longest odd block %llu at %llu;"
         " peak %zu bits at %llu; seconds %ld\n",
         (unsigned long long)rec_steps, (unsigned long long)rec_steps_at,
         (unsigned long long)rec_blk, (unsigned long long)rec_blk_at,
         rec_peak, (unsigned long long)rec_peak_at, (long)(time(0) - t0));
  return 0;
}

/* exact first odd run of odd n */
static int run_of(uint64_t n, val *v) {
  v->big = 0;
  v->s = n;
  int r = 0;
  while (v_odd(v)) {
    r++;
    v_step(v);
  }
  return r;
}

static int runs(int B) {
  val v;
  mpz_init(v.z);
  enum { RMAX = 128 };
  /* hist[b][r]: odd n in [2^(b-1), 2^b) with run exactly r */
  static uint64_t hist[65][RMAX];
  memset(hist, 0, sizeof hist);
  uint64_t lim = ((uint64_t)1) << B;
  int b = 1;
  uint64_t nextpow = 2;
  for (uint64_t n = 1; n < lim; n += 2) {
    while (n >= nextpow) { b++; nextpow <<= 1; }
    int r = run_of(n, &v);
    if (r >= RMAX) r = RMAX - 1;
    hist[b][r]++;
    if (r >= 30) printf("BIG run %d at %llu\n", r, (unsigned long long)n);
  }
  /* cumulative over n < 2^b, counts with run >= r */
  uint64_t cum[RMAX];
  memset(cum, 0, sizeof cum);
  for (int bb = 1; bb <= B; bb++) {
    for (int r = 0; r < RMAX; r++) cum[r] += hist[bb][r];
    int L = 0;
    for (int r = 0; r < RMAX; r++) if (cum[r]) L = r;
    printf("N=2^%d L=%d counts(run>=k, k=1..L):", bb, L);
    for (int k = 1; k <= L; k++) {
      uint64_t c = 0;
      for (int r = k; r < RMAX; r++) c += cum[r];
      printf(" %llu", (unsigned long long)c);
    }
    printf("\n");
  }
  return 0;
}

static int follow(int argc, char **argv) {
  mpz_t n;
  mpz_init(n);
  for (int i = 0; i < argc; i++) {
    mpz_set_str(n, argv[i], 10);
    uint64_t steps = 0, odds = 0, blk = 0, maxblk = 0, first = 0;
    int infirst = 1;
    size_t peak = mpz_sizeinbase(n, 2);
    while (mpz_cmp_ui(n, 1) != 0) {
      if (mpz_odd_p(n)) {
        odds++;
        blk++;
        if (blk > maxblk) maxblk = blk;
        if (infirst) first++;
        odd_big(n);
      } else {
        blk = 0;
        infirst = 0;
        mpz_fdiv_q_2exp(n, n, 1);
      }
      steps++;
      size_t b = mpz_sizeinbase(n, 2);
      if (b > peak) peak = b;
      if (steps > 100000000ULL) break;
    }
    printf("follow %s: steps %llu odd %llu first_run %llu longest_block %llu"
           " peakbits %zu %s\n",
           argv[i], (unsigned long long)steps, (unsigned long long)odds,
           (unsigned long long)first, (unsigned long long)maxblk, peak,
           mpz_cmp_ui(n, 1) == 0 ? "reached1" : "CAPPED");
  }
  return 0;
}

static int selftest(uint64_t count) {
  mpz_t z;
  mpz_init(z);
  uint64_t x = 88172645463325252ULL, bad = 0;
  for (uint64_t i = 0; i < count; i++) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    uint64_t n = (i < count / 2) ? (x % SMALL_LIM) | 1 : (i | 1);
    if (n >= SMALL_LIM) n = (SMALL_LIM - 1 - 2 * i) | 1;
    mpz_set_ui(z, n);
    odd_big(z);
    if (mpz_get_ui(z) != odd_small(n)) bad++;
  }
  printf("selftest %llu odd n: small vs GMP mismatches %llu\n",
         (unsigned long long)count, (unsigned long long)bad);
  return bad != 0;
}

int main(int argc, char **argv) {
  mpz_init(gt);
  mpz_init(gr);
  if (argc >= 3 && !strcmp(argv[1], "selftest"))
    return selftest(strtoull(argv[2], 0, 10));
  if (argc >= 4 && !strcmp(argv[1], "sweep"))
    return sweep(strtoull(argv[2], 0, 10), strtoull(argv[3], 0, 10));
  if (argc >= 3 && !strcmp(argv[1], "runs")) return runs(atoi(argv[2]));
  if (argc >= 3 && !strcmp(argv[1], "follow"))
    return follow(argc - 2, argv + 2);
  fprintf(stderr, "usage: rmap sweep LO HI | runs B | follow N...\n");
  return 2;
}
