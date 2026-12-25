/* sw2.c: fast exhaustive sweep for T(n) = n/2 (n even), R(n*beta) (n odd),
   beta = K^(1/M), R = floor (f), ceiling (c) or nearest (r).
   Same induction as sw.c (drop below the start / return to it = cycle /
   Brent check for entering a cycle with a larger minimum / 10^9-step cap).
   Arithmetic: floor(x*beta) from a fixed-point beta, certified:
   with B = floor(beta*2^P) (computed exactly by mpz_root), y = x*B satisfies
   x*beta*2^P - x < y <= x*beta*2^P, so floor((y + h)/2^P) (h = 2^(P-1) for
   rounding, else 0) is exact unless the low P bits of y + h exceed
   2^P - x - 1; in that rare case the exact mpz_root value is used.
     x < 2^64: P = 128, beta = 1 + F/2^128, 192-bit products in u128 pieces;
     x >= 2^64: GMP with P = 64 + 2*bits(B-table) chosen so 2^P > x * 2^64.
   build: cc -O2 -o sw2 sw2.c -lgmp -lm
   usage: sw2 K M ROUND LO HI                                             */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;
static u64 K; static int M; static char RND;
static u64 F1, F0;            /* (beta - 1) * 2^128 = F1:F0, floor */
static mpz_t BZ; static int PZ = 2048; /* floor(beta * 2^PZ) */
static mpz_t g1, g2, g3;
static u64 nfall = 0;
static void exactz(mpz_t out, const mpz_t x) { /* R(x*beta), exact */
  if (RND == 'r') { mpz_mul_2exp(g1, x, 1); mpz_pow_ui(g1, g1, M); mpz_mul_ui(g1, g1, K); mpz_root(g1, g1, M); mpz_add_ui(g1, g1, 1); mpz_fdiv_q_2exp(out, g1, 1); }
  else { mpz_pow_ui(g1, x, M); mpz_mul_ui(g1, g1, K); mpz_root(out, g1, M); if (RND == 'c') mpz_add_ui(out, out, 1); }
}
/* x < 2^64 odd: returns R(x*beta) as mpz-free u128 (fits: < 2^65) */
static int fast64(u64 x, u128 *out) {
  u128 lo = (u128)x * F0, hi = (u128)x * F1;     /* x*F = hi*2^64 + lo */
  u128 mid = (hi & 0xFFFFFFFFFFFFFFFFULL) + (lo >> 64);
  u128 ip = (hi >> 64) + (mid >> 64);            /* floor(x*F / 2^128) */
  u64 f1 = (u64)mid, f0 = (u64)lo;               /* frac = f1:f0 / 2^128 */
  if (RND == 'r') { u64 o = f1; f1 += 0x8000000000000000ULL; if (f1 < o) ip++; }
  /* uncertain if frac >= 1 - 2^-60 (error is < x/2^128 <= 2^-64) */
  if (f1 >= 0xFFFFFFFFFFFFFFF0ULL) return 0;
  u128 r = (u128)x + ip;
  if (RND == 'c') r++;
  *out = r; return 1;
}
static void bigstep(mpz_t x) { /* odd x >= 2^64 */
  size_t bx = mpz_sizeinbase(x, 2);
  if ((int)bx + 70 > PZ) { exactz(x, x); nfall++; return; }
  mpz_mul(g2, x, BZ);
  if (RND == 'r') { mpz_setbit(g3, 0); mpz_set_ui(g3, 1); mpz_mul_2exp(g3, g3, PZ - 1); mpz_add(g2, g2, g3); }
  /* low PZ bits must be <= 2^PZ - x - 1, i.e. (g2 mod 2^PZ) + x < 2^PZ */
  mpz_tdiv_r_2exp(g3, g2, PZ); mpz_add(g3, g3, x);
  if (mpz_sizeinbase(g3, 2) > (size_t)PZ) { exactz(x, x); nfall++; return; }
  mpz_fdiv_q_2exp(x, g2, PZ);
  if (RND == 'c') mpz_add_ui(x, x, 1);
}
int main(int argc, char **argv) {
  K = strtoull(argv[1], 0, 10); M = atoi(argv[2]); RND = argv[3][0];
  u64 lo = strtoull(argv[4], 0, 10), hi = strtoull(argv[5], 0, 10);
  mpz_inits(g1, g2, g3, BZ, NULL);
  mpz_ui_pow_ui(g1, 2, (unsigned long)M * PZ); mpz_mul_ui(g1, g1, K); mpz_root(BZ, g1, M);
  mpz_ui_pow_ui(g1, 2, (unsigned long)M * 128); mpz_mul_ui(g1, g1, K); mpz_root(g1, g1, M); /* floor(beta 2^128) */
  mpz_ui_pow_ui(g2, 2, 128); mpz_sub(g1, g1, g2);  /* (beta-1) 2^128, beta in (1,2) */
  F0 = mpz_getlimbn(g1, 0); F1 = mpz_getlimbn(g1, 1);
  if (mpz_sizeinbase(g1, 2) > 128) { fprintf(stderr, "beta out of (1,2)\n"); return 1; }
  mpz_t z, zs, zp, pk; mpz_inits(z, zs, zp, pk, NULL);
  if (!(lo & 1)) lo++;
  u64 ncyc = 0, nhigh = 0, nunres = 0, ngmp = 0, maxst = 0, maxst_n = 0, nodd = 0, nsteps = 0, pk_n = 0;
  for (u64 s = lo; s <= hi; s += 2) {
    u64 n = s, t = 0, saved = s, pw = 1; int status = 0, big = 0; u64 pk64 = s;
    for (;;) {
      if (!big) {
        if (n & 1) {
          u128 o;
          if (!fast64(n, &o)) { mpz_set_ui(z, n); exactz(z, z); nfall++;
            if (mpz_fits_ulong_p(z)) o = mpz_get_ui(z); else o = ((u128)mpz_getlimbn(z, 1) << 64) | mpz_getlimbn(z, 0); }
          nodd++;
          if (o >> 64) { /* leave 64-bit range */
            mpz_set_ui(z, (u64)(o >> 64)); mpz_mul_2exp(z, z, 64); mpz_add_ui(z, z, (u64)o);
            mpz_set_ui(zs, saved); if (mpz_cmp(zp, z) < 0) mpz_set(zp, z); big = 1; ngmp++; t++; goto checkbig; }
          n = (u64)o;
        } else n >>= 1;
        t++;
        if (n > pk64) pk64 = n;
        if (n < s) break;
        if (n == s) { status = 1; break; }
        if (n == saved) { status = 3; break; }
        if (t == pw) { pw <<= 1; saved = n; }
      } else {
        if (mpz_odd_p(z)) { bigstep(z); nodd++; } else mpz_fdiv_q_2exp(z, z, 1);
        t++;
      checkbig:
        if (mpz_cmp(zp, z) < 0) mpz_set(zp, z);
        if (mpz_cmp(z, zs) == 0) { status = 3; break; }
        if (t == pw) { pw <<= 1; mpz_set(zs, z); }
        if (mpz_sizeinbase(z, 2) <= 63) { n = mpz_get_ui(z); saved = mpz_fits_ulong_p(zs) ? mpz_get_ui(zs) : 0; big = 0;
          if (n < s) break; }
      }
      if (t > 1000000000ULL) { status = 2; break; }
    }
    nsteps += t;
    if (status == 1) { ncyc++; printf("CYCLE min %llu length %llu\n", s, t); }
    else if (status == 3) nhigh++;
    else if (status == 2) { nunres++; printf("UNRESOLVED %llu\n", s); }
    else if (t > maxst) { maxst = t; maxst_n = s; }
    if (big || mpz_sgn(zp)) { if (mpz_cmp(zp, pk) > 0) { mpz_set(pk, zp); pk_n = s; } mpz_set_ui(zp, 0); }
    if (mpz_cmp_ui(pk, pk64) < 0) { mpz_set_ui(pk, pk64); pk_n = s; }
  }
  gmp_printf("SUMMARY k=%llu m=%d %c odd starts %llu..%llu: cycles(min in range)=%llu into-higher=%llu unresolved=%llu gmp-orbits=%llu maxstop=%llu@%llu peak=%Zd@%llu oddfrac=%.5f steps=%llu fallbacks=%llu\n",
    K, M, RND, lo, hi, ncyc, nhigh, nunres, ngmp, maxst, maxst_n, pk, pk_n, (double)nodd / nsteps, nsteps, nfall);
  return 0;
}
