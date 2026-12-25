/* A third, separate implementation of the map.
 *   T(n) = n/2 (n even), round(n * 6^(1/3)) (n odd),
 *   exactly T(n) = (floor(cbrt(48 n^3)) + 1) / 2.
 * Written without reading the other sweeps' code.
 *
 * Small path (n < 2^40): exact integer cube root of 48 n^3 in unsigned
 * __int128, corrected until m^3 <= x < (m+1)^3.
 * Big path: fixed point n * floor(beta 2^P) >> P with P = bits(n) + 96;
 * the rounding is accepted only if the fractional part is at least 2^-80
 * away from 1/2, otherwise recomputed by mpz_root (counted as "exact").
 *
 * Modes:
 *   rsweep sweep LO HI        odd starts LO..HI, follow until < start
 *   rsweep below THR LO HI S  odd starts LO, LO+2S.. (step 2S) up to HI,
 *                             follow until < THR (THR = verified region)
 *   rsweep one N              follow N to 1, print steps, odd steps, peak
 * Starts may be given in decimal of any size for "one" and "below".
 */
#include <gmp.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef unsigned long long u64;

#define PMAX 40000
static mpz_t BETA; /* floor(6^(1/3) * 2^PMAX) */
static mpz_t t1, t2, t3;
static u64 n_exact = 0, n_big = 0;

static void init_beta(void) {
  /* floor(cbrt(6 * 2^(3 PMAX))) = floor(6^(1/3) 2^PMAX) exactly */
  mpz_init(BETA);
  mpz_ui_pow_ui(BETA, 2, 3 * PMAX);
  mpz_mul_ui(BETA, BETA, 6);
  mpz_root(BETA, BETA, 3);
  mpz_inits(t1, t2, t3, NULL);
}

static u64 icbrt128(u128 x) {
  u64 m = (u64)cbrtl((long double)x);
  while ((u128)m * m * m > x) m--;
  while ((u128)(m + 1) * (m + 1) * (m + 1) <= x) m++;
  return m;
}

static u64 t_small(u64 n) { /* n odd, n < 2^40 */
  u128 x = (u128)48 * n * n * n;
  u64 m = icbrt128(x);
  return (m + 1) / 2;
}

static void t_exact(mpz_t r, const mpz_t n) {
  mpz_pow_ui(t3, n, 3);
  mpz_mul_ui(t3, t3, 48);
  mpz_root(t3, t3, 3);
  mpz_add_ui(t3, t3, 1);
  mpz_fdiv_q_2exp(r, t3, 1);
}

static void t_big(mpz_t r, const mpz_t n) { /* n odd */
  size_t bits = mpz_sizeinbase(n, 2);
  size_t P = bits + 96;
  if (P > PMAX) {
    n_exact++;
    t_exact(r, n);
    return;
  }
  n_big++;
  mpz_fdiv_q_2exp(t1, BETA, PMAX - P); /* floor(beta 2^P) */
  mpz_mul(t1, t1, n);                  /* in [n beta 2^P - n, n beta 2^P] */
  /* add half, then floor: candidate round; check margin */
  mpz_set_ui(t2, 1);
  mpz_mul_2exp(t2, t2, P - 1);
  mpz_add(t1, t1, t2);
  mpz_fdiv_r_2exp(t2, t1, P); /* fractional part of (x + 1/2) * 2^P */
  /* error of x below truth is < n / 2^P < 2^-96; reject if frac is within
     2^-80 of 0 or of 1 (i.e. x within 2^-80 of a half-integer) */
  size_t lowb = P - 80;
  int bad = 0;
  if (mpz_sizeinbase(t2, 2) <= lowb || mpz_sgn(t2) == 0) bad = 1;
  else {
    mpz_set_ui(t3, 1);
    mpz_mul_2exp(t3, t3, P);
    mpz_sub(t3, t3, t2);
    if (mpz_sizeinbase(t3, 2) <= lowb) bad = 1;
  }
  if (bad) {
    n_exact++;
    t_exact(r, n);
    return;
  }
  mpz_fdiv_q_2exp(r, t1, P);
}

/* one step on mpz */
static void step(mpz_t n) {
  if (mpz_even_p(n)) mpz_fdiv_q_2exp(n, n, 1);
  else if (mpz_cmp_ui(n, 1ULL << 40) < 0 && mpz_fits_ulong_p(n))
    mpz_set_ui(n, t_small(mpz_get_ui(n)));
  else t_big(n, n);
}

/* follow start s until value < thr (or == s after leaving: cycle).
   returns steps; sets *peakbits, *odd; returns 0 and *cyc=1 on cycle;
   cap gives unresolved */
static mpz_t cur, peak;
static u64 follow(const mpz_t s, const mpz_t thr, u64 cap, u64 *odd,
                  int *flag) {
  u64 st = 0;
  *odd = 0;
  *flag = 0;
  mpz_set(cur, s);
  mpz_set(peak, s);
  while (mpz_cmp(cur, thr) >= 0) {
    /* fast path while small */
    if (mpz_fits_ulong_p(cur) && mpz_get_ui(cur) < (1ULL << 40)) {
      u64 v = mpz_get_ui(cur);
      if (v & 1) {
        (*odd)++;
        v = t_small(v);
      } else v >>= 1;
      mpz_set_ui(cur, v);
    } else {
      if (mpz_odd_p(cur)) (*odd)++;
      step(cur);
    }
    st++;
    if (mpz_cmp(cur, peak) > 0) mpz_set(peak, cur);
    if (mpz_cmp(cur, s) == 0) {
      *flag = 1;
      return st;
    }
    if (st >= cap) {
      *flag = 2;
      return st;
    }
  }
  return st;
}

static double mpz_log10(const mpz_t x) {
  long e;
  double d = mpz_get_d_2exp(&e, x);
  return log10(d) + e * log10(2.0);
}

int main(int argc, char **argv) {
  init_beta();
  mpz_inits(cur, peak, NULL);
  if (argc >= 4 && !strcmp(argv[1], "sweep")) {
    u64 lo = strtoull(argv[2], 0, 10), hi = strtoull(argv[3], 0, 10);
    if (!(lo & 1)) lo++;
    mpz_t s;
    mpz_init(s);
    u64 tot = 0, nst = 0, best = 0, bestat = 0, cyc = 0, unres = 0;
    double bpk = 0;
    u64 bpkat = 0;
    for (u64 n = lo; n <= hi; n += 2) {
      if (n == 1) continue;
      mpz_set_ui(s, n);
      u64 odd;
      int fl;
      u64 st = follow(s, s, 100000000ULL, &odd, &fl);
      if (fl == 1) {
        cyc++;
        printf("CYCLE start %llu len %llu\n", n, st);
      }
      if (fl == 2) {
        unres++;
        printf("UNRESOLVED %llu\n", n);
      }
      nst++;
      tot += st;
      if (st > best) best = st, bestat = n;
      double pl = mpz_log10(peak);
      if (pl > bpk) bpk = pl, bpkat = n;
    }
    printf("sweep %llu..%llu starts %llu steps %llu cycles %llu unresolved "
           "%llu longest %llu at %llu peak_log10 %.4f at %llu exact %llu "
           "bigsteps %llu\n",
           lo, hi, nst, tot, cyc, unres, best, bestat, bpk, bpkat, n_exact,
           n_big);
    return 0;
  }
  if (argc >= 6 && !strcmp(argv[1], "below")) {
    mpz_t thr, s, hi, stp;
    mpz_inits(thr, s, hi, stp, NULL);
    mpz_set_str(thr, argv[2], 10);
    mpz_set_str(s, argv[3], 10);
    mpz_set_str(hi, argv[4], 10);
    mpz_set_str(stp, argv[5], 10);
    mpz_mul_ui(stp, stp, 2);
    if (mpz_even_p(s)) mpz_add_ui(s, s, 1);
    u64 nst = 0, tot = 0, best = 0, cyc = 0, unres = 0;
    double bpk = 0;
    char bestat[200] = "", bpkat[200] = "";
    for (; mpz_cmp(s, hi) <= 0; mpz_add(s, s, stp)) {
      u64 odd;
      int fl;
      u64 st = follow(s, thr, 400000000ULL, &odd, &fl);
      if (fl == 1) {
        cyc++;
        gmp_printf("CYCLE start %Zd len %llu\n", s, st);
      }
      if (fl == 2) {
        unres++;
        gmp_printf("UNRESOLVED %Zd\n", s);
      }
      nst++;
      tot += st;
      if (st > best) {
        best = st;
        gmp_snprintf(bestat, 200, "%Zd", s);
      }
      double pl = mpz_log10(peak);
      if (pl > bpk) {
        bpk = pl;
        gmp_snprintf(bpkat, 200, "%Zd", s);
      }
    }
    gmp_printf("below thr %Zd: starts %llu steps %llu cycles %llu unresolved "
               "%llu longest %llu at %s peak_log10 %.4f at %s exact %llu\n",
               thr, nst, tot, cyc, unres, best, bestat, bpk, bpkat, n_exact);
    return 0;
  }
  if (argc >= 3 && !strcmp(argv[1], "one")) {
    mpz_t s, one;
    mpz_inits(s, one, NULL);
    mpz_set_str(s, argv[2], 10);
    mpz_set_ui(one, 2); /* stop at value < 2, i.e. at 1 */
    u64 odd;
    int fl;
    u64 st = follow(s, one, 2000000000ULL, &odd, &fl);
    gmp_printf("one %Zd: steps %llu odd %llu flag %d peak_log10 %.4f "
               "peak_digits %zu exact %llu\n",
               s, st, odd, fl, mpz_log10(peak), mpz_sizeinbase(peak, 10),
               n_exact);
    return 0;
  }
  if (argc >= 2 && !strcmp(argv[1], "selftest")) {
    gmp_randstate_t rs;
    gmp_randinit_default(rs);
    mpz_t n, a, b;
    mpz_inits(n, a, b, NULL);
    u64 bad = 0, cnt = 0;
    for (u64 i = 3; i < 3000000; i += 2) {
      mpz_set_ui(n, i);
      t_exact(a, n);
      if (mpz_get_ui(a) != t_small(i)) bad++;
      cnt++;
    }
    for (int k = 0; k < 200000; k++) {
      mpz_urandomb(n, rs, 41 + (k % 4000));
      mpz_setbit(n, 0);
      t_exact(a, n);
      t_big(b, n);
      if (mpz_cmp(a, b)) bad++;
      cnt++;
    }
    printf("selftest compared %llu, mismatches %llu, exact fallbacks %llu\n",
           cnt, bad, n_exact);
    return 0;
  }
  fprintf(stderr, "usage\n");
  return 1;
}
