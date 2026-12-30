#!/usr/bin/env python3
"""Hermetic verifier and value emitter for `cube-root-of-6-map`.

Uses only the Python standard library. Refuses `python3 -O` / `PYTHONOPTIMIZE`
and uses explicit RuntimeError checks alongside `ouropen_emit.Emitter.check`
so no validation assertion can ever be stripped.

The checks below cover the listed replays and ledger consistency only.
Historical sweeps are external inputs. Numerical drift summaries are estimates.

Recomputes the items below and writes every computed number and table of the
paper through `ouropen_emit`. It does not repeat the historical C/GMP sweeps up
to 3,621,000,001. For these it checks that their record, with 30 checksums, in
`data/sweep-provenance.json` is consistent, and it replays selected starts:
  1. Verbatim Section 1 Python witness box (start 3 and hidden-3n at 27).
  2. Exact integer cube criterion, T(1..20), hand trace of start 3 (Table 1),
     and exhaustive minimality of 15 (d=-1), 27 (d=0), 51 (d=+1), and 93 (double d=0).
  3. Pure exact integer cube-test verification (zero floating-point decisions) of
     record orbits 15, 49,775, 2,915,156,363, and 13,885,776,609,203,266,287 (Table 2),
     plus live certified replay of Tier 2 and Tier 3 headline records and classical Collatz 27.
  4. Exact three-odd-step block census across all odd starts 3..20,001
     (404,820 visited integers, 60,569 visited blocks, d in {-3..+3}, plus seed share).
  5. Certified fixed-point integer stopping-time sweep on 2..100,000 (cross-checked
     against exact cube tests on odd 1..20,001; 0 fallbacks).
  6. Consistency check of the record `data/sweep-provenance.json` (30 distinct
     valid 64-hex SHA-256 pins, contiguous odd coverage 3..3,621,000,001, 11
     pairwise-disjoint audit windows, 6/6 chunk-to-window record matches; Table 3).
  7. Lean-certified rational-interval-screened (zero binary floats) 80-digit Decimal
     cross-check of Theorem 4 across 1 <= a <= 266,344 plus higher pairs (Table 4).
  8. Floating-point estimates of the balance threshold and the coin-flip and
     Collatz drifts, plus a deterministic
     9-relative 3,000-bit parity-derived drift benchmark (0 fallbacks).
  9. Five negative-mutation controls (5/5).
"""

from __future__ import annotations

# Standard Library
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
import json
import math
from pathlib import Path
import random
import re
import statistics

# First Party
from ouropen_emit import Emitter

DATA_DIR = Path(__file__).resolve().parent / 'data'
HEX64 = re.compile(r'^[0-9a-f]{64}$')

# Certified rational intervals proved in pure-kernel Lean 4 (CycleBound.lean):
#   LN2_LO / 10^21 <= ln 2 <= LN2_HI / 10^21
#   LNB_LO / (3 * 10^21) <= ln beta <= LNB_HI / (3 * 10^21)
#   BETA_LO / 10^12 < beta < BETA_HI / 10^12
LN2_LO = 693147180559945309417
LN2_HI = 693147180559945309418
LNB_LO = 1791759469228055000812
LNB_HI = 1791759469228055000814
BETA_LO = 1817120592832
BETA_HI = 1817120592833
SCALE_LN = 3 * 10 ** 21
SCALE_BETA = 10 ** 12


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def format_tex_int(n: int) -> str:
    """Group digits in threes, including four-digit integers (`1{,}296`),
    matching Lean-pinned statements and house style."""
    sign = '-' if n < 0 else ''
    return sign + f'{abs(n):,}'.replace(',', '{,}')


class GroupedEmitter(Emitter):
    """Emitter whose integer values render with `format_tex_int`."""

    def emit(self, key, value, **kwargs):
        plain_int = isinstance(value, int) and not isinstance(value, bool)
        if plain_int and kwargs.get('tex') is None and not kwargs.get('fmt'):
            kwargs['tex'] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def run_box1_witness() -> tuple[list[int], list[int]]:
    """Execute the exact Section 1 Python witness box verbatim."""
    def icbrt(x):
        r = 1 << ((x.bit_length() + 2) // 3)
        while (s := (2 * r + x // (r * r)) // 3) < r: r = s
        return r
    T = lambda n: n // 2 if n % 2 == 0 else (icbrt(48 * n**3) + 1) // 2
    orbit = lambda n, k: [n] if k == 0 else [n] + orbit(T(n), k - 1)
    assert orbit(3, 7) == [3, 5, 9, 16, 8, 4, 2, 1]
    assert orbit(27, 4) == [27, 49, 89, 162, 81]  # 162 = 6*27, 81 = 3*27
    return orbit(3, 7), orbit(27, 4)


def icbrt(x: int) -> int:
    """Return floor(x^(1/3)) for integer x >= 0 via exact integer Newton iteration."""
    if x < 0:
        raise ValueError('x must be non-negative')
    if x < 2:
        return x
    r = 1 << ((x.bit_length() + 2) // 3)
    while True:
        s = (2 * r + x // (r * r)) // 3
        if s >= r:
            require(r ** 3 <= x < (r + 1) ** 3, f'icbrt bracket failed for {x}')
            return r
        r = s


def iroot(x: int, k: int) -> int:
    """Return floor(x^(1/k)) for integer x >= 0, k >= 2 via exact integer Newton iteration."""
    if x < 2:
        return x
    r = 1 << -(-x.bit_length() // k)
    while True:
        s = ((k - 1) * r + x // (r ** (k - 1))) // k
        if s >= r:
            require(r ** k <= x < (r + 1) ** k, f'iroot({k}) bracket failed')
            return r
        r = s


def odd_step_exact(n: int) -> int:
    """Return m = round(n * 6^(1/3)) via the exact cube test (2m-1)^3 < 48 n^3 < (2m+1)^3."""
    if n <= 0 or (n & 1) == 0:
        raise ValueError('n must be a positive odd integer')
    target = 48 * n * n * n
    m = (icbrt(target) + 1) // 2
    require((2 * m - 1) ** 3 < target < (2 * m + 1) ** 3, f'cube bracket failed at {n}')
    return m


def step_exact(n: int) -> int:
    """Exact single step of the cube-root-of-6 map T(n)."""
    return n >> 1 if (n & 1) == 0 else odd_step_exact(n)


class CertifiedRelativeMap:
    """Certified fixed-point evaluator for halving + floor/ceil/round(n * beta).

    For odd n, approximates n * beta using floor(beta * 2^P). Since the
    truncation error on the product is strictly in [0, n), rounding is proved
    exact whenever frac + n < 2^P; otherwise falls back to exact integer roots.
    """

    def __init__(self, K: int | str = 6, M: int = 3, mode: str = 'r', label: str = '') -> None:
        self.K = K
        self.M = M
        self.mode = mode
        self.label = label
        self.prec = 0
        self.fixed = 0
        self.fallbacks = 0
        self._buckets: dict[int, tuple[int, int, int, int]] = {}

    def floor_exact(self, x: int) -> int:
        if self.K == 'phi':
            return (x + iroot(5 * x * x, 2)) // 2
        return iroot(int(self.K) * (x ** self.M), self.M)

    def _beta_fixed(self, prec: int) -> int:
        if prec > self.prec:
            self.prec = max(prec, 2 * self.prec, 256)
            self.fixed = self.floor_exact(1 << self.prec)
        return self.fixed >> (self.prec - prec)

    def odd_exact(self, n: int) -> int:
        if self.mode == 'f':
            return self.floor_exact(n)
        if self.mode == 'c':
            return self.floor_exact(n) + 1
        return (self.floor_exact(2 * n) + 1) // 2

    def odd_step(self, n: int) -> int:
        prec = (n.bit_length() + 191) & ~127
        entry = self._buckets.get(prec)
        if entry is None:
            bp = self._beta_fixed(prec)
            one = 1 << prec
            half = one >> 1 if self.mode == 'r' else 0
            entry = (bp, half, one - 1, one)
            self._buckets[prec] = entry
        bp, half, mask, one = entry
        x = n * bp + half
        if (x & mask) + n >= one:
            self.fallbacks += 1
            return self.odd_exact(n)
        q = x >> prec
        return q + 1 if self.mode == 'c' else q

    def __call__(self, n: int) -> int:
        return n >> 1 if (n & 1) == 0 else self.odd_step(n)


def orbit_exact(start: int, limit: int = 10 ** 7) -> list[int]:
    """Follow start to 1 using pure exact integer cube tests at every odd step."""
    n = start
    path = [n]
    while n != 1 and len(path) <= limit:
        n = step_exact(n)
        path.append(n)
    require(n == 1, f'Orbit from {start} did not reach 1 within {limit} steps')
    return path


def stopping_time(start: int, fn, limit: int = 10 ** 7) -> tuple[int, int]:
    """Return (steps_to_drop_below_start, peak_value)."""
    n = start
    peak = start
    k = 0
    while True:
        n = fn(n)
        k += 1
        if n > peak:
            peak = n
        if n < start:
            return k, peak
        if k >= limit:
            raise RuntimeError(f'Stopping time limit exceeded for {start}')


def first_odd_run(start: int) -> int:
    """Count consecutive odd steps beginning at odd start."""
    require(start % 2 == 1, 'start must be odd')
    n = start
    run = 0
    while n % 2 == 1:
        run += 1
        n = odd_step_exact(n)
    return run


def has_three_odd_offset(n: int, target_d: int) -> bool:
    """Return True if n, T(n), T^2(n) are odd and T^3(n) = 6*n + target_d."""
    if n % 2 == 0:
        return False
    n1 = odd_step_exact(n)
    if n1 % 2 == 0:
        return False
    n2 = odd_step_exact(n1)
    if n2 % 2 == 0:
        return False
    n3 = odd_step_exact(n2)
    return n3 - 6 * n == target_d


def is_tripling_block(n: int) -> bool:
    return has_three_odd_offset(n, 0)


def collatz_steps(n: int) -> int:
    """Steps to 1 under the classical 3n+1 / n/2 Collatz map."""
    steps = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        steps += 1
    return steps


def check_hex64(val: str, label: str) -> str:
    require(isinstance(val, str) and bool(HEX64.fullmatch(val)), f'Invalid SHA-256 for {label}')
    return val


def check_contiguous_odd(
    chunks: list[dict],
    expected_lo: int,
    expected_hi: int,
    allowed_overlaps: set[int] | None = None,
) -> int:
    allowed = allowed_overlaps or set()
    require(bool(chunks), 'chunk list must be nonempty')
    require(chunks[0]['lo'] == expected_lo, f'expected start {expected_lo}, got {chunks[0]["lo"]}')
    require(chunks[-1]['hi'] == expected_hi, f'expected end {expected_hi}, got {chunks[-1]["hi"]}')
    for c in chunks:
        require(
            c['lo'] % 2 == 1 and c['hi'] % 2 == 1 and c['lo'] <= c['hi'],
            f'invalid odd interval [{c["lo"]}, {c["hi"]}]',
        )
    for prev, nxt in zip(chunks, chunks[1:]):
        if prev['hi'] + 2 == nxt['lo']:
            continue
        if prev['hi'] == nxt['lo'] and prev['hi'] in allowed:
            continue
        raise RuntimeError(f'Non-contiguous boundary: {prev["hi"]} -> {nxt["lo"]}')
    return (expected_hi - expected_lo) // 2 + 1


def audit_sweep_provenance(path: Path) -> dict[str, object]:
    """Self-contained provenance audit of data/sweep-provenance.json."""
    data = json.loads(path.read_text(encoding='utf-8'))
    require(data['target_odd_range'] == [3, 3621000001], 'target_odd_range mismatch')
    require(data['expected_unique_odd_starts'] == 1810500000, 'expected_unique_odd_starts mismatch')

    pinned: list[tuple[str, str]] = []
    for k, p in data['programs'].items():
        pinned.append((f'program:{k}', check_hex64(p['sha256'], k)))
    t1 = data['tier1_primary_1_to_1e9p1']
    pinned.append(('tier1_summary', check_hex64(t1['summary_log_sha256'], 'tier1_summary')))
    for c in t1['chunks']:
        pinned.append((f'tier1_chunk:{c["lo"]}', check_hex64(c['log_sha256'], str(c['lo']))))
    rc = data['tier1_independent_rechecks_3_to_1e9p1']
    for sub in ('low_subrange', 'middle_subrange', 'high_subrange'):
        obj = rc[sub]
        pinned.append((f'tier1_recheck:{sub}', check_hex64(obj['log_sha256'], sub)))
        if 'totals_log_sha256' in obj:
            pinned.append((f'tier1_recheck:{sub}:totals', check_hex64(obj['totals_log_sha256'], f'{sub}_totals')))
    t2 = data['tier2_single_program_1e9p3_to_2e9p1']
    pinned.append(('tier2_totals', check_hex64(t2['totals_log_sha256'], 'tier2_totals')))
    for c in t2['chunks']:
        pinned.append((f'tier2_chunk:{c["lo"]}', check_hex64(c['log_sha256'], str(c['lo']))))
    t3 = data['tier3_single_program_2e9p3_to_3621e6p1']
    pinned.append(('tier3_totals', check_hex64(t3['totals_log_sha256'], 'tier3_totals')))
    for c in t3['chunks']:
        pinned.append((f'tier3_chunk:{c["lo"]}', check_hex64(c['log_sha256'], str(c['lo']))))
    aw = t3['independent_audit_windows']
    pinned.append(('tier3_windows', check_hex64(aw['log_sha256'], 'tier3_windows')))

    n_progs = len(data['programs'])
    n_pinned = len(pinned)
    n_logs = n_pinned - n_progs
    require(n_progs == 5 and n_logs == 25 and n_pinned == 30, f'Unexpected pin counts: {n_progs}/{n_logs}')
    require(len({sha for _, sha in pinned}) == n_pinned, 'Duplicate SHA-256 detected among pinned files')

    # Tier 1 primary
    t1_chunks = t1['chunks']
    n_t1_incl_1 = check_contiguous_odd(t1_chunks, 1, 1000000001, set(t1['overlap_endpoints']))
    require(n_t1_incl_1 == 500000001, f'Tier 1 count mismatch: {n_t1_incl_1}')
    for i, c in enumerate(t1_chunks):
        if i == 0:
            require(c['cycles_min_in_range'] == 1 and c['trivial_cycle_at_1'] is True, 'Tier 1 chunk 0 mismatch')
        else:
            require(c['cycles_min_in_range'] == 0 and c['trivial_cycle_at_1'] is False, f'Tier 1 chunk {i} cycle')
        require(c['into_higher'] == 0 and c['unresolved'] == 0 and c['fallbacks'] == 0, f'Tier 1 chunk {i} anomaly')
    t1_primary_steps = sum(c['steps'] for c in t1_chunks)

    # Tier 1 independent rechecks
    low = rc['low_subrange']
    mid_chunks = rc['middle_subrange']['chunks']
    high = rc['high_subrange']
    n_recheck = check_contiguous_odd([low] + mid_chunks + [high], 3, 1000000001)
    require(n_recheck == 500000000, f'Tier 1 recheck count mismatch: {n_recheck}')
    require(low['cycles_through_start'] == 0 and low['unresolved'] == 0 and low['exact_fallbacks'] == 0, 'low anomaly')
    mid_starts = sum(c['starts'] for c in mid_chunks)
    mid_steps = sum(c['steps'] for c in mid_chunks)
    for c in mid_chunks:
        require(c['starts'] == (c['hi'] - c['lo']) // 2 + 1, 'mid chunk starts mismatch')
        require(c['cycles'] == 0 and c['unresolved'] == 0 and c['exact_fallbacks'] == 0, 'mid anomaly')
    require(high['cycles_through_start'] == 0 and high['unresolved'] == 0 and high['exact_fallbacks'] == 0, 'high anomaly')

    # Tier 2
    t2_chunks = t2['chunks']
    n_t2 = check_contiguous_odd(t2_chunks, 1000000003, 2000000001)
    t2_starts = sum(c['starts'] for c in t2_chunks)
    t2_steps = sum(c['steps'] for c in t2_chunks)
    require(n_t2 == t2_starts == 500000000, 'Tier 2 starts mismatch')
    for c in t2_chunks:
        require(c['starts'] == (c['hi'] - c['lo']) // 2 + 1, 'Tier 2 chunk starts mismatch')
        require(c['cycles_through_start'] == 0 and c['unresolved'] == 0 and c['exact_fallbacks'] == 0, 'Tier 2 anomaly')

    # Tier 3
    t3_chunks = t3['chunks']
    n_t3 = check_contiguous_odd(t3_chunks, 2000000003, 3621000001)
    t3_starts = sum(c['starts'] for c in t3_chunks)
    t3_steps = sum(c['steps'] for c in t3_chunks)
    require(n_t3 == t3_starts == 810500000, 'Tier 3 starts mismatch')
    for c in t3_chunks:
        require(c['starts'] == (c['hi'] - c['lo']) // 2 + 1, 'Tier 3 chunk starts mismatch')
        require(c['cycles_through_start'] == 0 and c['unresolved'] == 0 and c['exact_fallbacks'] == 0, 'Tier 3 anomaly')

    # Tier 3 11 pairwise-disjoint audit windows + 6/6 record matching
    wins = sorted(aw['windows'], key=lambda w: (w['lo'], w['hi']))
    require(len(wins) == 11, f'Expected 11 audit windows, got {len(wins)}')
    for w in wins:
        require(w['lo'] % 2 == 1 and w['hi'] % 2 == 1, 'Non-odd audit window endpoint')
        require(2000000003 <= w['lo'] <= w['hi'] <= 3621000001, 'Audit window out of Tier 3 range')
        require(w['starts'] == (w['hi'] - w['lo']) // 2 + 1, 'Audit window starts mismatch')
        require(w['cycles'] == 0 and w['unresolved'] == 0, 'Audit window anomaly')
    for prev, nxt in zip(wins, wins[1:]):
        require(prev['hi'] < nxt['lo'], 'Overlapping audit windows detected')
    win_starts = sum(w['starts'] for w in wins)
    win_steps = sum(w['steps'] for w in wins)

    records_matched = 0
    for c in t3_chunks:
        recs = c['records']
        for metric in ('longest_drop', 'longest_odd_block', 'peak_bits'):
            rec = recs[metric]
            start, val = rec['start'], rec['value']
            require(c['lo'] <= start <= c['hi'] and start % 2 == 1, f'Record out of chunk: {metric}')
            covering = [w for w in wins if w['lo'] <= start <= w['hi']]
            require(len(covering) == 1, f'Expected unique covering window for {metric} start {start}')
            w_rec = covering[0]['records'][metric]
            require(w_rec['start'] == start and w_rec['value'] == val, f'Record mismatch for {metric}')
            records_matched += 1
    require(records_matched == 6, f'Expected 6 matched records, got {records_matched}')

    total_unique = n_recheck + t2_starts + t3_starts
    require(total_unique == data['expected_unique_odd_starts'], 'Deduplicated total mismatch')
    pct_audit = 100.0 * win_starts / t3_starts
    t3_peak_rec = max((c['records']['peak_bits'] for c in t3_chunks), key=lambda r: r['value'])
    t3_drop_rec = max((c['records']['longest_drop'] for c in t3_chunks), key=lambda r: r['value'])

    return {
        'n_pinned': n_pinned,
        'n_progs': n_progs,
        'n_logs': n_logs,
        't1_chunks': len(t1_chunks),
        't1_overlap': t1['overlap_endpoints'][0],
        't1_primary_steps': t1_primary_steps,
        't1_starts': n_recheck,
        't1_low_steps': low['steps'],
        't1_mid_starts': mid_starts,
        't1_mid_steps': mid_steps,
        't1_high_steps': high['steps'],
        't2_chunks': len(t2_chunks),
        't2_starts': t2_starts,
        't2_steps': t2_steps,
        't3_chunks': len(t3_chunks),
        't3_starts': t3_starts,
        't3_steps': t3_steps,
        't3_peak_bits': t3_peak_rec['value'],
        't3_peak_start': t3_peak_rec['start'],
        't3_drop_val': t3_drop_rec['value'],
        't3_drop_start': t3_drop_rec['start'],
        'win_count': len(wins),
        'win_starts': win_starts,
        'win_steps': win_steps,
        'win_pct': pct_audit,
        'records_matched': records_matched,
        'total_unique': total_unique,
    }


def verify_cycle_floors() -> dict[str, object]:
    """Certifiably evaluate Theorem 4 over all 1 <= a <= 266,344.

    Candidate selection and screening use ONLY exact integer intervals derived
    from the Lean-certified rational enclosures of ln 2, ln beta, and beta
    (zero binary floating-point decisions). Any surviving pair (or L <= 3,000)
    is evaluated to 80 decimal digits and checked against all five strict cutoffs.
    """
    getcontext().prec = 80
    ln6 = Decimal(6).ln()
    ln2 = Decimal(2).ln()
    ln_beta = ln6 / Decimal(3)
    beta = ln_beta.exp()

    def bound_m(a: int, b: int) -> Decimal:
        diff = abs(Decimal(a) * ln_beta - Decimal(b) * ln2)
        expo = (-diff / Decimal(a)).exp()
        return Decimal(1) / (Decimal(2) * beta * (Decimal(1) - expo))

    max_le_20 = (Decimal(0), 0, 0)
    max_le_400 = (Decimal(0), 0, 0)
    max_le_3000 = (Decimal(0), 0, 0)
    max_lt_88369 = Decimal(0)
    max_lt_266345 = Decimal(0)
    first_above_2e9 = None
    first_above_3621e6 = None
    survivors_at_266345 = []
    top_survivors = []

    tol = Decimal('1e-40')
    screen_cap = 700_000_000
    rhs_coeff = 2 * BETA_LO * screen_cap - SCALE_BETA

    for a in range(1, 266345):
        b_lo = (a * LNB_LO) // (3 * LN2_HI)
        b_hi = (a * LNB_HI) // (3 * LN2_LO) + 1
        for b in range(max(1, b_lo), b_hi + 1):
            L = a + b
            if L <= 3000:
                bm = bound_m(a, b)
                if L <= 20 and bm > max_le_20[0] + tol:
                    max_le_20 = (bm, a, b)
                if L <= 400 and bm > max_le_400[0] + tol:
                    max_le_400 = (bm, a, b)
                if bm > max_le_3000[0] + tol:
                    max_le_3000 = (bm, a, b)
                if bm > max_lt_88369:
                    max_lt_88369 = bm
                if bm > max_lt_266345:
                    max_lt_266345 = bm
                continue

            lo_diff = a * LNB_LO - 3 * b * LN2_HI
            hi_diff = a * LNB_HI - 3 * b * LN2_LO
            if lo_diff > 0:
                min_diff = lo_diff
            elif hi_diff < 0:
                min_diff = -hi_diff
            else:
                min_diff = 0

            if min_diff > 0 and a * SCALE_LN * SCALE_BETA <= rhs_coeff * min_diff:
                continue

            bm = bound_m(a, b)
            if L < 88369 and bm > max_lt_88369:
                max_lt_88369 = bm
            if L < 266345 and bm > max_lt_266345:
                max_lt_266345 = bm
            if bm > Decimal(2000000001):
                top_survivors.append((L, a, b, bm))
                if first_above_2e9 is None or L < first_above_2e9[0]:
                    first_above_2e9 = (L, a, b, bm)
            if bm > Decimal(3621000001):
                if L == 266345:
                    survivors_at_266345.append((a, b, bm))
                if first_above_3621e6 is None or L < first_above_3621e6[0]:
                    first_above_3621e6 = (L, a, b, bm)

    require(max_le_20[0] < Decimal('88.14'), 'L <= 20 cap failed')
    require(max_le_400[0] < Decimal('20952.14'), 'L <= 400 cap failed')
    require(max_le_3000[0] < Decimal('12574884.79'), 'L <= 3000 cap failed')
    require(max_lt_88369 < Decimal('708000000'), 'L < 88369 cap failed')
    require(max_lt_266345 < Decimal('3620904122'), 'L < 266345 cap failed')
    require(len(survivors_at_266345) == 1 and survivors_at_266345[0][:2] == (143069, 123276), 'uniqueness failed')

    extra_pairs = [
        ('Next convergent pair', 190537, 164177),
        ('Additional pair', 238005, 205078),
    ]
    extra_bounds = [(lbl, a + b, a, b, bound_m(a, b)) for lbl, a, b in extra_pairs]

    return {
        'max_le_20': max_le_20,
        'max_le_400': max_le_400,
        'max_le_3000': max_le_3000,
        'max_lt_88369': max_lt_88369,
        'max_lt_266345': max_lt_266345,
        'first_above_2e9': first_above_2e9,
        'first_above_3621e6': first_above_3621e6,
        'survivors_above_2e9': sorted(top_survivors),
        'extra_bounds': extra_bounds,
    }


def compute_odd_run_polygon_areas(max_t: int = 11) -> dict[str, object]:
    """Compute exact algebraic areas p_t in Q(6^(1/3)) of Theorem 5's cells U_t (zero binary floats).

    Uses exact arithmetic in Q(beta) (Fraction triples a0 + a1*beta + a2*beta^2),
    certified 10^-40 integer cube-bracket sign tests (B_LO^3 < 6*10^120 < B_HI^3),
    and the closed-form Jacobian-1/6 strip area formula on [x0,x1] x [y0,y1] intersected
    with z0 <= beta^2 x + beta y <= z1. Final decimal summaries use 80-digit Decimal.
    """
    scale = 10 ** 40
    b_lo = icbrt(6 * (scale ** 3))
    b_hi = b_lo + 1
    require(b_lo ** 3 < 6 * (scale ** 3) < b_hi ** 3, 'Certified 10^-40 beta bracket failed')
    b2_lo = (b_lo * b_lo) // scale
    b2_hi = (b_hi * b_hi) // scale + 1
    require(b2_lo ** 3 < 36 * (scale ** 3) < b2_hi ** 3, 'Certified 10^-40 beta^2 bracket failed')

    def qadd(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return (u[0] + v[0], u[1] + v[1], u[2] + v[2])

    def qsub(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return (u[0] - v[0], u[1] - v[1], u[2] - v[2])

    def qmul(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return (
            u[0] * v[0] + 6 * (u[1] * v[2] + u[2] * v[1]),
            u[0] * v[1] + u[1] * v[0] + 6 * u[2] * v[2],
            u[0] * v[2] + u[1] * v[1] + u[2] * v[0],
        )

    def qscale(u: tuple[Fraction, Fraction, Fraction], s: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        return (u[0] * s, u[1] * s, u[2] * s)

    def qsign(u: tuple[Fraction, Fraction, Fraction]) -> int:
        a0, a1, a2 = u
        if a0 == 0 and a1 == 0 and a2 == 0:
            return 0
        den = math.lcm(a0.denominator, a1.denominator, a2.denominator)
        i0 = a0.numerator * (den // a0.denominator)
        i1 = a1.numerator * (den // a1.denominator)
        i2 = a2.numerator * (den // a2.denominator)
        lo = i0 * scale + (i1 * b_lo if i1 >= 0 else i1 * b_hi) + (i2 * b2_lo if i2 >= 0 else i2 * b2_hi)
        hi = i0 * scale + (i1 * b_hi if i1 >= 0 else i1 * b_lo) + (i2 * b2_hi if i2 >= 0 else i2 * b2_lo)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        raise RuntimeError(f'Ambiguous Q(beta) sign at 10^-40 for {u}')

    def qmax(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return u if qsign(qsub(u, v)) >= 0 else v

    def qmin(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return u if qsign(qsub(u, v)) <= 0 else v

    zero = (Fraction(0), Fraction(0), Fraction(0))
    half = (Fraction(1, 2), Fraction(0), Fraction(0))
    neg_half = (Fraction(-1, 2), Fraction(0), Fraction(0))
    beta_q = (Fraction(0), Fraction(1), Fraction(0))
    beta2_q = (Fraction(0), Fraction(0), Fraction(1))
    inf_q = (Fraction(10 ** 9), Fraction(0), Fraction(0))
    neg_inf_q = (Fraction(-10 ** 9), Fraction(0), Fraction(0))

    def clamp_sq(s: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return qmul(s, s) if qsign(s) > 0 else zero

    def strip_area(
        x0: tuple[Fraction, Fraction, Fraction],
        x1: tuple[Fraction, Fraction, Fraction],
        y0: tuple[Fraction, Fraction, Fraction],
        y1: tuple[Fraction, Fraction, Fraction],
        z0: tuple[Fraction, Fraction, Fraction],
        z1: tuple[Fraction, Fraction, Fraction],
    ) -> tuple[Fraction, Fraction, Fraction]:
        if qsign(qsub(x1, x0)) <= 0 or qsign(qsub(y1, y0)) <= 0 or qsign(qsub(z1, z0)) <= 0:
            return zero
        xx0, xx1 = qmul(beta2_q, x0), qmul(beta2_q, x1)
        yy0, yy1 = qmul(beta_q, y0), qmul(beta_q, y1)
        w = qsub(xx1, xx0)
        h = qsub(yy1, yy0)
        wh = qadd(w, h)
        orig = qadd(xx0, yy0)

        def tri(z: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
            s = qsub(z, orig)
            return qadd(qsub(qsub(clamp_sq(s), clamp_sq(qsub(s, w))), clamp_sq(qsub(s, h))), clamp_sq(qsub(s, wh)))

        return qscale(qsub(tri(z1), tri(z0)), Fraction(1, 12))

    states: list[tuple[tuple[tuple[Fraction, Fraction, Fraction], ...], list[tuple[int, tuple[Fraction, Fraction, Fraction]]], list[int]]] = [
        ((neg_half, half, neg_half, half, neg_inf_q, inf_q), [(1, zero), (1, zero)], [])
    ]
    areas: list[tuple[Fraction, Fraction, Fraction]] = [(Fraction(1), Fraction(0), Fraction(0))]
    counts = [1]
    for t in range(1, max_t + 1):
        nxt = []
        tot = zero
        m = t + 1
        k = m % 3
        for bounds, eqs, ds in states:
            for d in (-3, -1, 1, 3):
                nds = ds + [d]
                if m == 2:
                    s_m = -1
                    c_m = (Fraction(d), Fraction(0), Fraction(0))
                else:
                    sp, cp = eqs[m - 3]
                    s_m = 6 * sp
                    c_m = qadd(qscale(cp, Fraction(6)), (Fraction(d), Fraction(-nds[m - 3]), Fraction(0)))
                inv_s = Fraction(1, abs(s_m))
                if s_m > 0:
                    a_lo = qscale(qsub(neg_half, c_m), inv_s)
                    a_hi = qscale(qsub(half, c_m), inv_s)
                else:
                    a_lo = qscale(qsub(c_m, half), inv_s)
                    a_hi = qscale(qsub(c_m, neg_half), inv_s)
                b = list(bounds)
                b[2 * k] = qmax(b[2 * k], a_lo)
                b[2 * k + 1] = qmin(b[2 * k + 1], a_hi)
                ar = strip_area(b[0], b[1], b[2], b[3], b[4], b[5])
                if qsign(ar) > 0:
                    tot = qadd(tot, ar)
                    nxt.append((tuple(b), eqs + [(s_m, c_m)], nds))
        areas.append(tot)
        counts.append(len(nxt))
        states = nxt

    getcontext().prec = 80
    d_ln6 = Decimal(6).ln()
    d_ln2 = Decimal(2).ln()
    d_beta = (d_ln6 / Decimal(3)).exp()

    def to_dec(u: tuple[Fraction, Fraction, Fraction]) -> Decimal:
        return (
            Decimal(u[0].numerator) / Decimal(u[0].denominator)
            + (Decimal(u[1].numerator) / Decimal(u[1].denominator)) * d_beta
            + (Decimal(u[2].numerator) / Decimal(u[2].denominator)) * d_beta * d_beta
        )

    p_prev = to_dec(areas[max_t - 1])
    p_curr = to_dec(areas[max_t])
    rho = p_curr / p_prev
    slope = d_ln2 / (-rho.ln())
    intercept = Decimal(max_t + 3) + ((p_curr / Decimal(8)).ln() / d_ln2) * slope
    return {
        'areas_exact': areas,
        'p_prev_dec': p_prev,
        'p_curr_dec': p_curr,
        'counts': counts,
        'rho': rho,
        'slope': slope,
        'intercept': intercept,
        'max_t': max_t,
    }


def run_nine_map_drift_benchmark() -> list[dict[str, object]]:
    """Deterministic replay of the 9-relative 3,000-bit drift benchmark.

    Reports the step-pooled parity-derived drift estimator f ln(beta) - (1-f) ln 2
    together with the equal-weight across-trajectory batch standard error (identical
    to pooled weighting whenever all 40 starts reach the 25,000-step cap, as holds
    for round(n*6^(1/3)) and its floor/ceiling siblings).
    """
    maps_spec = [
        ('f_sqrt2', 2, 2, 'f', r'floor(n*sqrt2)'),
        ('f_sqrt3', 3, 2, 'f', r'floor(n*sqrt3)'),
        ('r_phi', 'phi', 1, 'r', r'round(n*phi)'),
        ('r_cbrt5', 5, 3, 'r', r'round(n*5^(1/3))'),
        ('f_cbrt6', 6, 3, 'f', r'floor(n*6^(1/3))'),
        ('c_cbrt6', 6, 3, 'c', r'ceil(n*6^(1/3))'),
        ('r_cbrt6', 6, 3, 'r', r'round(n*6^(1/3))'),
        ('r_cbrt7', 7, 3, 'r', r'round(n*7^(1/3))'),
        ('f_qtrt15', 15, 4, 'f', r'floor(n*15^(1/4))'),
    ]
    ln2 = math.log(2.0)
    rng = random.Random(1)
    starts = 40
    bits = 3000
    max_steps = 25000
    floor_val = 1 << 600
    rows = []
    for key, K, M, mode, label in maps_spec:
        fn = CertifiedRelativeMap(K, M, mode, label)
        lb = math.log((1.0 + math.sqrt(5.0)) / 2.0) if K == 'phi' else math.log(int(K)) / M
        per_start: list[float] = []
        tot_steps = 0
        tot_odd = 0
        for _ in range(starts):
            n = rng.getrandbits(bits) | (1 << (bits - 1))
            s = 0
            o = 0
            while s < max_steps and n > floor_val:
                o += n & 1
                n = fn(n)
                s += 1
            tot_steps += s
            tot_odd += o
            per_start.append((o * lb - (s - o) * ln2) / s)
        require(fn.fallbacks == 0, f'Unexpected fallback in {label}')
        f_odd = tot_odd / tot_steps
        drift = f_odd * lb - (1.0 - f_odd) * ln2
        se = statistics.stdev(per_start) / math.sqrt(len(per_start))
        coin = (lb - ln2) / 2.0
        rows.append({
            'key': key,
            'label': label,
            'beta': math.exp(lb),
            'odd_share': f_odd,
            'drift': drift,
            'se': se,
            'coin': coin,
            'steps': tot_steps,
            'fallbacks': fn.fallbacks,
        })
    return rows


def run_negative_controls() -> list[str]:
    """Run all five negative-mutation controls with strict checks."""
    results = []

    def floor_step(n: int) -> int:
        return n >> 1 if n % 2 == 0 else icbrt(6 * n ** 3)

    require(floor_step(1) == 1, 'Control 1: floor_step(1) != 1')
    seen: dict[int, int] = {}
    x = 11
    found_period = None
    for step_idx in range(100):
        if x in seen:
            found_period = step_idx - seen[x]
            require(found_period == 24 and x == 11 and seen[x] == 0, 'Control 1 period mismatch')
            break
        seen[x] = step_idx
        x = floor_step(x)
    require(found_period == 24, 'Control 1 failed')
    results.append('mut_floor_sibling: fixed point {1} and exact least-period-24 cycle at 11')

    def ceil_step(n: int) -> int:
        return n >> 1 if n % 2 == 0 else icbrt(6 * n ** 3) + 1

    require(ceil_step(3) == 6 and ceil_step(6) == 3, 'Control 2: {3, 6} failed')
    require(ceil_step(5) == 10 and ceil_step(10) == 5, 'Control 2: {5, 10} failed')
    results.append('mut_ceil_sibling: nontrivial 2-cycles {3, 6} and {5, 10}')

    m3 = odd_step_exact(3)
    require(m3 == 5, 'Control 3: T(3) != 5')
    require((2 * m3 - 1) ** 3 < 48 * 27 < (2 * m3 + 1) ** 3, 'Control 3: valid bracket failed')
    require(not ((2 * 6 - 1) ** 3 < 48 * 27 < (2 * 6 + 1) ** 3), 'Control 3: perturbed m=6 passed')
    results.append('mut_cube_bracket: wrong rounding m=6 for n=3 rejected (11^3=1331 > 1296)')

    found_d3 = None
    for n in range(3, 10000, 2):
        n1 = odd_step_exact(n)
        if n1 % 2 == 1:
            n2 = odd_step_exact(n1)
            if n2 % 2 == 1:
                n3 = odd_step_exact(n2)
                if abs(n3 - 6 * n) == 3:
                    found_d3 = (n, n1, n2, n3, n3 - 6 * n)
                    break
    require(found_d3 == (4831, 8779, 15953, 28989, 3), 'Control 4: d=+3 witness mismatch')
    results.append(f'mut_d_bound_2: exact d=+3 witness {found_d3[0]}->{found_d3[1]}->{found_d3[2]}->{found_d3[3]}')

    getcontext().prec = 80
    ln_beta = Decimal(6).ln() / Decimal(3)
    ln2 = Decimal(2).ln()
    beta = ln_beta.exp()
    diff_88369 = abs(Decimal(47468) * ln_beta - Decimal(40901) * ln2)
    m_88369 = Decimal(1) / (Decimal(2) * beta * (Decimal(1) - (-diff_88369 / Decimal(47468)).exp()))
    require(Decimal(2000000001) < m_88369 < Decimal(3621000001), 'Control 5: bracket failed')
    results.append(f'mut_sweep_threshold: 88,369-step bound {m_88369:.2f} strictly in (2e9+1, 3.621e9+1)')

    return results


def main() -> int:
    if not __debug__:
        raise RuntimeError('compute.py refuses python3 -O / PYTHONOPTIMIZE so no check can be stripped.')

    e = GroupedEmitter()

    print('=== SECTION 1: BOX 1 WITNESS, CUBE CRITERION, WORKED STARTS, AND MINIMALITY ===')
    b3, b27 = run_box1_witness()
    e.check('box1_start3', b3 == [3, 5, 9, 16, 8, 4, 2, 1])
    e.check('box1_start27', b27 == [27, 49, 89, 162, 81])

    p3 = orbit_exact(3)
    e.check('start3_orbit', p3 == [3, 5, 9, 16, 8, 4, 2, 1])
    e.check('trivial_cycle_1_2', step_exact(1) == 2 and step_exact(2) == 1)

    start3_rows = []
    for idx in range(len(p3) - 1):
        cur, nxt = p3[idx], p3[idx + 1]
        if cur % 2 == 1:
            lo, hi, mid = 2 * nxt - 1, 2 * nxt + 1, 48 * (cur ** 3)
            rule = f'${lo}^3 = {format_tex_int(lo**3)} < 48 \\cdot {cur}^3 = {format_tex_int(mid)} < {hi}^3 = {format_tex_int(hi**3)}$'
        else:
            rule = f'even: ${cur} / 2 = {nxt}$'
        start3_rows.append(f'{idx} & {cur} & {nxt} & {rule} \\\\')
    m1 = odd_step_exact(1)
    start3_rows.append(
        f'{len(p3)-1} & 1 & {m1} & '
        f'${2*m1-1}^3 = {(2*m1-1)**3} < 48 \\cdot 1^3 = {48} < {2*m1+1}^3 = {(2*m1+1)**3}$ \\\\'
    )
    e.emit_table('start3_rows', '\n'.join(start3_rows))

    first20 = [step_exact(n) for n in range(1, 21)]
    e.check('T_1_to_20', first20 == [2, 1, 5, 2, 9, 3, 13, 4, 16, 5, 20, 6, 24, 7, 27, 8, 31, 9, 35, 10])

    # Minimality of 15 (d=-1), 27 (d=0), 51 (d=+1), and 93 (double d=0)
    e.check('min_d_neg1_15', has_three_odd_offset(15, -1) and all(not has_three_odd_offset(n, -1) for n in range(1, 15, 2)))
    e.check('min_d_0_27', is_tripling_block(27) and all(not is_tripling_block(n) for n in range(1, 27, 2)))
    e.check('min_d_pos1_51', has_three_odd_offset(51, 1) and all(not has_three_odd_offset(n, 1) for n in range(1, 51, 2)))
    e.check(
        'min_double_d0_93',
        is_tripling_block(93) and is_tripling_block(3 * 93)
        and all(not (is_tripling_block(n) and is_tripling_block(3 * n)) for n in range(1, 93, 2)),
    )
    p93 = [93]
    for _ in range(8):
        p93.append(step_exact(p93[-1]))
    e.check('orbit_93_8steps', p93 == [93, 169, 307, 558, 279, 507, 921, 1674, 837])
    print('Start 3, T(1..20), and minimality of 15, 27, 51, 93 verified.')

    print('\n=== SECTION 2: RECORD TRAJECTORIES (PURE EXACT CUBE TEST) ===')
    rec_specs = [
        ('s3', 3, 'Hand example (Table~\\ref{tab:start3})'),
        ('s15', 15, 'Small long-wandering start'),
        ('s49775', 49775, 'Stopping record on $[2, 10^5]$'),
        ('s2915m', 2915156363, 'Upper-tier stopping record'),
        ('s64bit', 13885776609203266287, '$64$-bit $70$-odd-run witness'),
    ]
    rec_rows = []
    s15_steps_val = 0
    s29_start_val, s29_stop_val = 0, 0
    for tag, start, role in rec_specs:
        path = orbit_exact(start)
        steps = len(path) - 1
        odd_cnt = sum(x & 1 for x in path[:-1])
        peak = max(path)
        peak_step = path.index(peak)
        peak_bits = peak.bit_length()
        peak_digits = len(str(peak))
        stop_k = next(i for i, x in enumerate(path) if i > 0 and x < start)
        rec_rows.append(
            f'${format_tex_int(start)}$ & ${format_tex_int(steps)}$ & ${format_tex_int(odd_cnt)}$ & '
            f'${format_tex_int(stop_k)}$ & ${format_tex_int(peak_bits)}$ / ${format_tex_int(peak_digits)}$ & '
            f'${format_tex_int(peak_step)}$ & {role} \\\\'
        )
        if tag == 's3':
            e.check('rec_s3', (steps, odd_cnt, stop_k, peak_bits, peak_digits, peak_step) == (7, 3, 6, 5, 2, 3))
        elif tag == 's15':
            s15_steps_val = steps
            e.check('rec_s15', (steps, odd_cnt, stop_k, peak_bits, peak_digits, peak_step) == (12356, 6635, 12353, 135, 41, 10159))
            e.emit('s15_steps', steps, note='Total steps to 1 for start 15')
            e.emit('s15_odd', odd_cnt, note='Odd steps to 1 for start 15')
            e.emit('s15_stop', stop_k, note='Stopping time for start 15')
            e.emit('s15_peak_bits', peak_bits, note='Peak bit length for start 15')
            e.emit('s15_peak_digits', peak_digits, note='Peak decimal digit count for start 15')
            e.emit('s15_peak_step', peak_step, note='Peak step index for start 15')
            e.emit('s15_peak_exact', peak, note='Exact peak integer of start 15')
            mant15 = peak / (10 ** (peak_digits - 1))
            e.emit('s15_peak_mant', f'{mant15:.4f}', tex=f'{mant15:.4f}', note='Peak mantissa for start 15')
            e.emit('s15_peak_exp', peak_digits - 1, note='Peak power-of-10 exponent for start 15')
            e.check('s15_prefix12', path[:12] == [15, 27, 49, 89, 162, 81, 147, 267, 485, 881, 1601, 2909])
        elif tag == 's49775':
            e.check('rec_s49775', (steps, odd_cnt, stop_k, peak_bits, peak_digits, peak_step) == (50984, 27378, 38546, 241, 73, 14527))
            e.emit('s49_start', start, note='Longest stopping-time start in 2..100,000')
            e.emit('s49_steps', steps, note='Total steps to 1 for 49,775')
            e.emit('s49_odd', odd_cnt, note='Odd steps for 49,775')
            e.emit('s49_stop', stop_k, note='Stopping time for 49,775')
            e.emit('s49_peak_bits', peak_bits, note='Peak bit length for 49,775')
            e.emit('s49_peak_step', peak_step, note='Peak step for 49,775')
        elif tag == 's2915m':
            s29_start_val, s29_stop_val = start, stop_k
            e.check('rec_s2915m', (steps, odd_cnt, stop_k, peak_bits, peak_digits, peak_step) == (198333, 106519, 185127, 494, 149, 114199))
            e.emit('s29_start', start, note='Upper-tier stopping record start')
            e.emit('s29_steps', steps, note='Total steps to 1 for 2,915,156,363')
            e.emit('s29_odd', odd_cnt, note='Odd steps for 2,915,156,363')
            e.emit('s29_stop', stop_k, note='Stopping time for 2,915,156,363')
            e.emit('s29_peak_bits', peak_bits, note='Peak bit length for 2,915,156,363')
            e.emit('s29_peak_digits', peak_digits, note='Peak decimal digits for 2,915,156,363')
            e.emit('s29_peak_step', peak_step, note='Peak step for 2,915,156,363')
        elif tag == 's64bit':
            run_len = first_odd_run(start)
            after_bits = path[run_len].bit_length()
            e.check('rec_s64', (steps, odd_cnt, stop_k, peak_bits, peak_digits, peak_step, run_len, after_bits) == (33713, 18075, 17057, 257, 78, 28547, 70, 124))
            e.check('rec_s64_after_even', path[run_len] % 2 == 0)
            e.emit('s64_start', start, note='64-bit 70-odd-run witness')
            e.emit('s64_run', run_len, note='Initial consecutive odd-step run length')
            e.emit('s64_after_bits', after_bits, note='Bit length after 70 consecutive odd steps')
            e.emit('s64_steps', steps, note='Total steps to 1 for 64-bit witness')
            e.emit('s64_peak_bits', peak_bits, note='Peak bit length for 64-bit witness')
            e.emit('s64_peak_step', peak_step, note='Peak step for 64-bit witness')
        print(f'  {tag} ({start}): steps={steps}, odd={odd_cnt}, stop={stop_k}, peak={peak_bits}b/{peak_digits}d@{peak_step}')
    e.emit_table('record_rows', '\n'.join(rec_rows))

    col27 = collatz_steps(27)
    e.check('collatz_27_steps', col27 == 111)
    e.emit('collatz_27_steps', col27, note='Classical Collatz steps from 27 to 1')
    e.emit('s15_collatz27_ratio', f'{s15_steps_val / col27:.1f}', tex=f'{s15_steps_val / col27:.1f}', note='Ratio of start-15 steps to classical Collatz 27 steps')

    print('\n=== SECTION 3: THREE-ODD-STEP CENSUS (ODD STARTS 3..20,001) ===')
    seen: set[int] = set()
    seed_qual = 0
    seed_d0 = 0
    for s in range(3, 20002, 2):
        n1 = odd_step_exact(s)
        if n1 & 1:
            n2 = odd_step_exact(n1)
            if n2 & 1:
                seed_qual += 1
                if odd_step_exact(n2) == 6 * s:
                    seed_d0 += 1
        n = s
        while n != 1 and n not in seen:
            seen.add(n)
            n = step_exact(n)

    counts: Counter[int] = Counter()
    for n in seen:
        if n & 1:
            n1 = odd_step_exact(n)
            if n1 & 1:
                n2 = odd_step_exact(n1)
                if n2 & 1:
                    n3 = odd_step_exact(n2)
                    counts[n3 - 6 * n] += 1
    total_blocks = sum(counts.values())
    e.check('census_seen', len(seen) == 404820)
    e.check('census_blocks', total_blocks == 60569)
    e.check('census_counts', dict(counts) == {-3: 8, -2: 2935, -1: 16876, 0: 20891, 1: 16918, 2: 2909, 3: 32})
    e.check('census_seed_qual', (seed_d0, seed_qual) == (758, 2521))

    e.emit('census_seen', len(seen), note='Distinct visited integers before 1 from odd 3..20,001')
    e.emit('census_blocks', total_blocks, note='Distinct visited three-odd-step block starts')
    for d, lbl in ((-3, 'm3'), (-2, 'm2'), (-1, 'm1'), (0, '0'), (1, 'p1'), (2, 'p2'), (3, 'p3')):
        cval = counts[d]
        pct = 100.0 * cval / total_blocks
        e.emit(f'census_d_{lbl}', cval, note=f'Block count at d={d:+d}')
        e.emit(f'census_pct_{lbl}', f'{pct:.2f}', tex=f'{pct:.2f}', note=f'Percentage at d={d:+d}')
    d0_pct_1 = 100.0 * counts[0] / total_blocks
    even_pct = 100.0 * (counts[-2] + counts[0] + counts[2]) / total_blocks
    pm2_pct = 100.0 * (counts[-2] + counts[2]) / total_blocks
    odd_pct = 100.0 * (counts[-3] + counts[-1] + counts[1] + counts[3]) / total_blocks
    seed_d0_pct = 100.0 * seed_d0 / seed_qual
    e.emit('census_pct_0_1d', f'{d0_pct_1:.1f}', tex=f'{d0_pct_1:.1f}', note='1-decimal share at d=0')
    e.emit('census_pct_even', f'{even_pct:.2f}', tex=f'{even_pct:.2f}', note='Even offset share')
    e.emit('census_pct_pm2_1d', f'{pm2_pct:.1f}', tex=f'{pm2_pct:.1f}', note='d=+-2 share')
    e.emit('census_pct_odd', f'{odd_pct:.2f}', tex=f'{odd_pct:.2f}', note='Odd offset share')
    e.emit('census_pct_odd_1d', f'{odd_pct:.1f}', tex=f'{odd_pct:.1f}', note='1-decimal odd offset share')
    e.emit('seed_d0', seed_d0, note='Qualifying odd seeds in 3..20,001 with d=0')
    e.emit('seed_qual', seed_qual, note='Qualifying odd seeds in 3..20,001')
    e.emit('seed_d0_pct', f'{seed_d0_pct:.2f}', tex=f'{seed_d0_pct:.2f}', note='Percentage of qualifying seeds with d=0')
    print(f'Census: seen={len(seen)}, blocks={total_blocks}, d=0: {counts[0]} ({d0_pct_1:.2f}%)')

    print('\n=== SECTION 4: CERTIFIED STOPPING-TIME SWEEP 2..100,000 + LIVE HEADLINE CHECKS ===')
    fast_map = CertifiedRelativeMap(6, 3, 'r', 'round(n*6^(1/3))')
    for n in range(1, 20002, 2):
        require(fast_map.odd_step(n) == odd_step_exact(n), f'Fast/exact mismatch at {n}')
    total_sweep_steps = 0
    best_stop = (0, 0)
    for s in range(2, 100001):
        k, _ = stopping_time(s, fast_map)
        total_sweep_steps += k
        if k > best_stop[0]:
            best_stop = (k, s)
    e.check('base_sweep_steps', total_sweep_steps == 6193555)
    e.check('base_sweep_best', best_stop == (38546, 49775))
    e.check('base_sweep_fallbacks', fast_map.fallbacks == 0)
    e.emit('base_sweep_steps', total_sweep_steps, note='Total stopping steps on 2..100,000')

    # Live-verify Tier 2 and Tier 3 headline records via certified fixed-point arithmetic
    k_t2_stop, _ = stopping_time(1089006337, fast_map)
    _, pk_t2_big = stopping_time(1449917797, fast_map)
    t2_peak_digits = len(str(pk_t2_big))
    _, pk_t3_big = stopping_time(2543465379, fast_map)
    t3_peak_bits_live = pk_t3_big.bit_length()
    e.check('t2_headline_stop', k_t2_stop == 176913)
    e.check('t2_headline_peak', t2_peak_digits == 243)
    e.check('t3_headline_peak', t3_peak_bits_live == 950)
    e.check('headline_fallbacks_zero', fast_map.fallbacks == 0)
    e.emit('t2_headline_stop', k_t2_stop, note='Tier 2 headline stopping time at 1,089,006,337')
    e.emit('t2_headline_peak_digits', t2_peak_digits, note='Tier 2 headline peak digits at 1,449,917,797')
    print(f'Base sweep 2..100,000: {total_sweep_steps} steps, max stop {best_stop[0]} at {best_stop[1]}, 0 fallbacks.')

    print('\n=== SECTION 5: SWEEP PROVENANCE AUDIT (data/sweep-provenance.json) ===')
    prov = audit_sweep_provenance(DATA_DIR / 'sweep-provenance.json')
    e.check('prov_30_pins', prov['n_pinned'] == 30)
    e.check('prov_unique_starts', prov['total_unique'] == 1810500000)
    e.check('prov_audit_windows', prov['win_count'] == 11 and prov['win_starts'] == 11000009)
    e.check('prov_records_matched', prov['records_matched'] == 6)
    e.check('prov_t3_drop_matches_live', (prov['t3_drop_start'], prov['t3_drop_val']) == (s29_start_val, s29_stop_val))
    e.check('prov_t3_peak_matches_live', (prov['t3_peak_start'], prov['t3_peak_bits']) == (2543465379, t3_peak_bits_live))
    k_prov_drop, _ = stopping_time(prov['t3_drop_start'], fast_map)
    _, pk_prov_peak = stopping_time(prov['t3_peak_start'], fast_map)
    e.check('prov_t3_live_replay_bind', k_prov_drop == prov['t3_drop_val'] and pk_prov_peak.bit_length() == prov['t3_peak_bits'] and fast_map.fallbacks == 0)
    e.emit('prov_n_pinned', prov['n_pinned'], note='SHA-256-pinned historical files in sweep-provenance.json')
    e.emit('prov_n_progs', prov['n_progs'], note='Historical C/GMP programs pinned in sweep-provenance.json')
    e.emit('prov_n_logs', prov['n_logs'], note='Historical sweep logs pinned in sweep-provenance.json')
    e.emit('prov_t1_chunks', prov['t1_chunks'], note='Primary Tier 1 chunks')
    e.emit('prov_t1_starts', prov['t1_starts'], note='Tier 1 odd starts 3..10^9+1')
    e.emit('prov_t1_mid_starts', prov['t1_mid_starts'], note='Tier 1 middle recheck odd starts')
    e.emit('prov_t1_mid_steps', prov['t1_mid_steps'], note='Tier 1 middle recheck steps')
    e.emit('prov_t2_starts', prov['t2_starts'], note='Tier 2 odd starts')
    e.emit('prov_t2_steps', prov['t2_steps'], note='Tier 2 total steps')
    e.emit('prov_t3_starts', prov['t3_starts'], note='Tier 3 odd starts')
    e.emit('prov_t3_steps', prov['t3_steps'], note='Tier 3 total steps')
    e.emit('prov_t3_peak_bits', prov['t3_peak_bits'], note='Tier 3 peak bit length')
    e.emit('prov_t3_peak_start', prov['t3_peak_start'], note='Tier 3 peak start')
    e.emit('prov_win_count', prov['win_count'], note='Independent pairwise-disjoint audit windows')
    e.emit('prov_win_starts', prov['win_starts'], note='Total audit-window odd starts')
    e.emit('prov_win_steps', prov['win_steps'], note='Total audit-window steps')
    e.emit('prov_win_pct', f'{prov["win_pct"]:.2f}', tex=f'{prov["win_pct"]:.2f}', note='Audit sample percentage (2 decimals)')
    e.emit('prov_total_unique', prov['total_unique'], note='Total unique odd starts 3..3,621,000,001')
    e.emit_ratio('prov_records_ratio', int(prov['records_matched']), 6, sep='/', note='Chunk-to-window record matches')

    sweep_rows = [
        f'$2 \\le n \\le 100{{,}}000$ (all $n$) & Live replay (\\texttt{{compute.py}}) & '
        f'${format_tex_int(total_sweep_steps)}$ steps; max stop ${format_tex_int(best_stop[0])}$ at ${format_tex_int(best_stop[1])}$ & Archived live replay \\\\',
        f'$3 \\le n \\le 10^9 + 1$ & Two checks per start & '
        f'${format_tex_int(int(prov["t1_starts"]))}$ odd starts; $0$ cycles, $0$ unresolved & Historical logs (pinned) \\\\',
        f'$10^9 + 3$ to $2{{,}}000{{,}}000{{,}}001$ & Single C/GMP program & '
        f'${format_tex_int(int(prov["t2_starts"]))}$ odd starts; ${format_tex_int(int(prov["t2_steps"]))}$ steps & Historical logs (pinned) \\\\',
        f'$2{{,}}000{{,}}000{{,}}003$ to $3{{,}}621{{,}}000{{,}}001$ & Upper sweep $+$ ${prov["win_pct"]:.2f}\\%$ audit & '
        f'${format_tex_int(int(prov["t3_starts"]))}$ odd starts; ${format_tex_int(int(prov["t3_steps"]))}$ steps & Historical logs (pinned) \\\\',
    ]
    e.emit_table('sweep_rows', '\n'.join(sweep_rows))
    print(f'Sweep provenance: {prov["n_pinned"]} pins, {prov["total_unique"]} starts, {prov["win_starts"]} audited ({prov["win_pct"]:.4f}%), 6/6 records matched.')

    print('\n=== SECTION 6: CERTIFIED INTEGER-SCREENED 80-DIGIT CYCLE-FLOOR SCAN ===')
    cf = verify_cycle_floors()
    m20, a20, b20 = cf['max_le_20']
    m400, a400, b400 = cf['max_le_400']
    m3000, a3000, b3000 = cf['max_le_3000']
    L1, a1, b1, bm1 = cf['first_above_2e9']
    semi = [x for x in cf['survivors_above_2e9'] if x[0] == 177976][0]
    L2, a2, b2, bm2 = cf['first_above_3621e6']
    (_, L_ex1, a_ex1, b_ex1, bm_ex1), (_, L_ex2, a_ex2, b_ex2, bm_ex2) = cf['extra_bounds']

    e.check('cf_pairs', (a20, b20) == (7, 6) and (a400, b400) == (159, 137) and (a3000, b3000) == (665, 573))
    e.check('cf_convergents', (L1, a1, b1) == (88369, 47468, 40901) and semi[:3] == (177976, 95601, 82375) and (L2, a2, b2) == (266345, 143069, 123276))

    pow2_exp = 3 * b2 - a2
    e.check('cf_pow2_exp', pow2_exp == 226759)
    e.emit('cf_pow2_exp', pow2_exp, note='Exponent 3b - a in 3^143069 ~= 2^226759')
    e.emit('cf_semi_L', semi[0], note='Critical semiconvergent length 177,976')
    e.emit('cf_semi_a', semi[1], note='Critical semiconvergent odd count 95,601')
    e.emit('cf_semi_b', semi[2], note='Critical semiconvergent halving count 82,375')
    e.emit('cf_semi_B', f'{semi[3]:,.2f}'.replace(',', '{,}'), tex=f'{semi[3]:,.2f}'.replace(',', '{,}'), note='Critical semiconvergent B(a,b)')
    e.emit('cf_88369_B_sci', f'{bm1 / Decimal(10**9):.4f}', tex=f'{bm1 / Decimal(10**9):.4f}', note='B(47468, 40901) / 10^9')
    m_cap_88369 = int(bm1) + 1
    e.check('cf_88369_m_cap', m_cap_88369 == 3585106061 and bm1 < Decimal(m_cap_88369))
    e.emit('cf_88369_m_cap', m_cap_88369, note='Strict integer upper bound ceil(B(47468, 40901))')
    e.emit('cf_266345_B_sci', f'{bm2 / Decimal(10**10):.4f}', tex=f'{bm2 / Decimal(10**10):.4f}', note='B(143069, 123276) / 10^10')

    def fmt_dec2(val: Decimal) -> str:
        return f'{val:,.2f}'.replace(',', '{,}')

    cf_rows = [
        f'${a20+b20}$ & ${a20}$ & ${b20}$ & ${fmt_dec2(m20)}$ & Cleared ($L \\le 20$) \\\\',
        f'${a400+b400}$ & ${a400}$ & ${b400}$ & ${fmt_dec2(m400)}$ & Cleared ($L \\le 400$) \\\\',
        f'${format_tex_int(a3000+b3000)}$ & ${a3000}$ & ${b3000}$ & ${fmt_dec2(m3000)}$ & Cleared ($L \\le 3{{,}}000$) \\\\',
        f'${format_tex_int(L1)}$ & ${format_tex_int(a1)}$ & ${format_tex_int(b1)}$ & ${fmt_dec2(bm1)}$ & Cleared ($S$) \\\\',
        f'${format_tex_int(semi[0])}$ & ${format_tex_int(semi[1])}$ & ${format_tex_int(semi[2])}$ & ${fmt_dec2(semi[3])}$ & Cleared ($S$) \\\\',
        f'${format_tex_int(L2)}$ & ${format_tex_int(a2)}$ & ${format_tex_int(b2)}$ & ${fmt_dec2(bm2)}$ & \\textbf{{Unsettled floor}} \\\\',
        f'${format_tex_int(L_ex1)}$ & ${format_tex_int(a_ex1)}$ & ${format_tex_int(b_ex1)}$ & ${bm_ex1 / Decimal(10**12):.3f} \\times 10^{{12}}$ & Unsettled \\\\',
        f'${format_tex_int(L_ex2)}$ & ${format_tex_int(a_ex2)}$ & ${format_tex_int(b_ex2)}$ & ${bm_ex2 / Decimal(10**10):.3f} \\times 10^{{10}}$ & Unsettled \\\\',
    ]
    e.emit_table('cycle_floor_rows', '\n'.join(cf_rows))
    print(f'Cycle floors verified: semiconvergent B={semi[3]:.2f}, floor B={bm2:.2f}.')

    print('\n=== SECTION 7: BALANCE, DRIFT CONSTANTS, AND 9-MAP 3,000-BIT BENCHMARK ===')
    beta_f = 6.0 ** (1.0 / 3.0)
    ln_beta_f = math.log(6.0) / 3.0
    ln2_f = math.log(2.0)
    bal_odd = ln2_f / (ln2_f + ln_beta_f)
    coin_drift = (ln_beta_f - ln2_f) / 2.0
    collatz_drift = (math.log(3.0) - 2.0 * ln2_f) / 3.0
    d_bound_f = (beta_f ** 2 + beta_f + 1.0) / 2.0
    non_near_slope = 1.0 / (beta_f * ln2_f)
    non_near_const = 1.0 / (2.0 * beta_f)
    non_near_cap = int(math.ceil((266344 * non_near_slope + non_near_const) / 1000.0)) * 1000

    e.emit('beta_10d', f'{beta_f:.10f}', tex=f'{beta_f:.10f}', note='10-decimal approximation of 6^(1/3)')
    e.emit('ln_beta_5d', f'{ln_beta_f:.5f}', tex=f'{ln_beta_f:.5f}', note='ln(6^(1/3))')
    e.emit('ln2_5d', f'{ln2_f:.5f}', tex=f'{ln2_f:.5f}', note='ln 2')
    e.emit('p_bal_5d', f'{bal_odd:.5f}', tex=f'{bal_odd:.5f}', note='Zero-drift odd share ln 2 / (ln 2 + ln beta)')
    e.emit('coin_drift_5d', f'{coin_drift:.5f}', tex=f'{coin_drift:.5f}', note='Coin-flip drift (ln beta - ln 2)/2')
    e.emit('coin_drift_4d', f'{coin_drift:.4f}', tex=f'{coin_drift:.4f}', note='4-decimal coin-flip drift')
    e.emit('collatz_drift_5d', f'{collatz_drift:.5f}', tex=f'{collatz_drift:.5f}', note='Classical Collatz drift (ln 3 - 2 ln 2)/3')
    e.emit('d_bound_4d', f'{d_bound_f:.4f}', tex=f'{d_bound_f:.4f}', note='Numerical (beta^2 + beta + 1)/2')
    e.emit('non_near_slope', f'{math.ceil(non_near_slope * 1000) / 1000:.3f}', tex=f'{math.ceil(non_near_slope * 1000) / 1000:.3f}', note='Upper bound on 1/(beta ln 2)')
    e.emit('non_near_const', f'{math.ceil(non_near_const * 100) / 100:.2f}', tex=f'{math.ceil(non_near_const * 100) / 100:.2f}', note='Upper bound on 1/(2 beta)')
    e.emit('non_near_cap', non_near_cap, note='Upper bound on non-nearest-b m for a <= 266,344')

    poly = compute_odd_run_polygon_areas(11)
    e.check('poly_p0_is_1', poly['areas_exact'][0] == (Fraction(1), Fraction(0), Fraction(0)))
    e.check('poly_cells_10_11', poly['counts'][10] == 890 and poly['counts'][11] == 1566)
    poly_den = 80621568
    e.check('poly_p10_exact', [c * poly_den for c in poly['areas_exact'][10]] == [2881656, -202896, -719568])
    e.check('poly_p11_exact', [c * poly_den for c in poly['areas_exact'][11]] == [-1233000, 837012, -65088])
    e.check('poly_rho_11', abs(poly['rho'] - Decimal('0.5330764168364117659')) < Decimal('1e-18'))
    e.emit('poly_rho', f'{poly["rho"]:.5f}', tex=f'{poly["rho"]:.5f}', note='Exact Q(beta) finite-depth area ratio p_11 / p_10 (5 decimals)')
    e.emit('poly_slope', f'{poly["slope"]:.5f}', tex=f'{poly["slope"]:.5f}', note='Heuristic record-run slope 1 / log2(p_10 / p_11)')
    e.emit('poly_intercept_abs', f'{abs(poly["intercept"]):.2f}', tex=f'{abs(poly["intercept"]):.2f}', note='Magnitude of heuristic record-run intercept from p_11')
    print(f'Exact Q(beta) polygon areas: t=10 cells={poly["counts"][10]}, t=11 cells={poly["counts"][11]}, p_11/p_10={poly["rho"]:.12f}, slope={poly["slope"]:.5f}, intercept={poly["intercept"]:+.2f}')

    drift_rows = run_nine_map_drift_benchmark()
    dmap = {r['key']: r for r in drift_rows}
    r6 = dmap['r_cbrt6']
    f6 = dmap['f_cbrt6']
    c6 = dmap['c_cbrt6']
    f15 = dmap['f_qtrt15']
    e.check('drift_r6_match', abs(r6['drift'] - (-0.00657)) < 1e-5 and abs(r6['se'] - 0.00076) < 1e-5)
    e.check('drift_f6_match', abs(f6['drift'] - (-0.04429)) < 1e-5)
    e.check('drift_c6_match', abs(c6['drift'] - (-0.04600)) < 1e-5)
    e.check('drift_f15_match', abs(f15['drift'] - (-0.00701)) < 1e-5)

    r6_gap = abs(r6['drift'] - r6['coin'])
    f6_gap = abs(f6['drift'] - f6['coin'])
    c6_gap = abs(c6['drift'] - c6['coin'])
    e.emit('drift_r6_odd_5d', f'{r6["odd_share"]:.5f}', tex=f'{r6["odd_share"]:.5f}', note='Measured odd share on 3,000-bit benchmark')
    e.emit('drift_r6_odd_4d', f'{r6["odd_share"]:.4f}', tex=f'{r6["odd_share"]:.4f}', note='4-decimal measured odd share on 3,000-bit benchmark')
    e.emit('drift_r6_bal_margin', f'{bal_odd - r6["odd_share"]:.4f}', tex=f'{bal_odd - r6["odd_share"]:.4f}', note='Approximate distance (four decimals) below zero-drift balance threshold')
    e.emit('drift_r6_coin_ratio', f'{coin_drift / r6["drift"]:.1f}', tex=f'{coin_drift / r6["drift"]:.1f}', note='Ratio of coin-flip drift to measured 3,000-bit drift')
    e.emit('drift_r6_collatz_ratio', f'{collatz_drift / r6["drift"]:.1f}', tex=f'{collatz_drift / r6["drift"]:.1f}', note='Ratio of Collatz drift to measured 3,000-bit drift')
    e.emit('drift_r6_val', f'{r6["drift"]:.5f}', tex=f'{r6["drift"]:.5f}', note='Measured parity-derived drift of round(n*6^(1/3))')
    e.emit('drift_r6_val_4d', f'{r6["drift"]:.4f}', tex=f'{r6["drift"]:.4f}', note='4-decimal measured drift of round(n*6^(1/3))')
    e.emit('drift_r6_se', f'{r6["se"]:.5f}', tex=f'{r6["se"]:.5f}', note='Standard error of 3,000-bit drift')
    e.emit('drift_r6_gap', f'{r6_gap:.3f}', tex=f'{r6_gap:.3f}', note='Gap from coin-flip baseline for round(n*6^(1/3))')
    e.emit('drift_f6_val', f'{f6["drift"]:.5f}', tex=f'{f6["drift"]:.5f}', note='Measured drift of floor(n*6^(1/3))')
    e.emit('drift_c6_val', f'{c6["drift"]:.5f}', tex=f'{c6["drift"]:.5f}', note='Measured drift of ceil(n*6^(1/3))')
    e.emit('drift_sib_gap_lo', f'{min(f6_gap, c6_gap):.3f}', tex=f'{min(f6_gap, c6_gap):.3f}', note='Minimum sibling gap from coin-flip')
    e.emit('drift_sib_gap_hi', f'{max(f6_gap, c6_gap):.3f}', tex=f'{max(f6_gap, c6_gap):.3f}', note='Maximum sibling gap from coin-flip')
    e.emit('drift_f15_beta', f'{f15["beta"]:.5f}', tex=f'{f15["beta"]:.5f}', note='15^(1/4) value')
    e.emit('drift_f15_val', f'{f15["drift"]:.5f}', tex=f'{f15["drift"]:.5f}', note='Measured drift of floor(n*15^(1/4))')
    e.emit('drift_f15_coin', f'{f15["coin"]:.5f}', tex=f'{f15["coin"]:.5f}', note='Coin-flip drift of floor(n*15^(1/4))')
    e.emit('drift_f15_gap', f'{f15["drift"] - f15["coin"]:.5f}',
           note='Parity contribution above the fair-coin drift for floor(n*15^(1/4))')
    for row in drift_rows:
        e.emit(f'bench_{row["key"]}_drift', f'{row["drift"]:.5f}', tex=f'{row["drift"]:.5f}', auxiliary=True)
        e.emit(f'bench_{row["key"]}_coin', f'{row["coin"]:.5f}', tex=f'{row["coin"]:.5f}', auxiliary=True)
        print(f'  {row["label"]:18s} odd={row["odd_share"]:.5f} drift={row["drift"]:+.5f} (se={row["se"]:.5f}) coin={row["coin"]:+.5f}')

    print('\n=== SECTION 8: NEGATIVE-MUTATION CONTROLS (5/5) ===')
    neg = run_negative_controls()
    e.check('negative_controls_5_of_5', len(neg) == 5)
    e.emit_ratio('controls', len(neg), len(neg), sep='/', note='All five negative-mutation controls pass')
    for line in neg:
        print(f'  PASS: {line}')

    e.save()
    print('\nALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
