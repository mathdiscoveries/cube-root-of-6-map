/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubeRoot6Map.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Cycle-Length Lower-Bound Inequality and Pure-Kernel Cycle Floors

Formalizes **Theorem 4 (`thm:cycle-bound`)**, **Proposition 6(5)**, the cycle-floor half of
**Proposition 7 (`prop:committed-sweep`)**, and Negative-Mutation Control #5 of Draft 1:

1. **Theorem 4 (Cycle-Length Lower-Bound Inequality):** Any nontrivial cycle `C` (`C ≠ {1, 2}`)
   with least element `m`, `a ≥ 1` odd steps, and `b ≥ 1` halvings (`L = a + b`) satisfies:
   * `Odd m` and `3 ≤ m`, `a * log β ≠ b * log 2` (since `6^a ≠ 2^(3 b)`),
   * `m < 1 / (2 β (1 - exp (-|a log β - b log 2| / a)))`,
   * if `S ≥ 1` and every `1 ≤ n ≤ S` reaches `1`, then `S < m` and
     `|a log β - b log 2| < -a * log (1 - 1 / (2 β S))`,
   * if `|a log β - b log 2| ≥ log 2 / 2`, then `m < a / (β log 2) + 1 / (2 β)`.
2. **High-precision pure-kernel `log 2` and `log 3` bounds:** Using `monotoneOn_of_deriv_nonneg`
   for the `atanh` expansion of `log ((1 + x)/(1 - x))` and the exact rational identities
   `2 = (16/15)^7 (25/24)^5 (81/80)^3`, `3 = (16/15)^11 (25/24)^8 (81/80)^5`, we certify `log 2`
   and `log 3` in pure-kernel Lean 4, each in an interval of width `10^(-21)` (`log_two_bounds`,
   `log_three_bounds`).
3. **Master Unimodular Cycle-Floor Theorem:** Let `(q₀, p₀)` and `(q₁, p₁)` form a unimodular
   basis of `ℤ²` with natural coordinates and `q₀, q₁ ≥ 1`. Suppose `Δ₀ = q₀ log β - p₀ log 2`
   and `Δ₁ = q₁ log β - p₁ log 2` have opposite signs. For any `c : ℕ` with `c * |Δ₁| < |Δ₀|`,
   every pair `a, b : ℕ` with `a ≥ 1` and
   `a + b < (q₀ + p₀) + (c + 1) * (q₁ + p₁)` satisfies
   `|a log β - b log 2| / a ≥ min (|Δ₀| / q₀) (min (|Δ₁| / q₁) ((|Δ₀| - c * |Δ₁|) / (q₀ + c * q₁)))`.
4. **All five exhaustive cycle-floor bounds (zero brute-force scanning!):**
   * `L ≤ 20 → m < 88.14` (hence `m ≤ 88`),
   * `L ≤ 400 → m < 20952.14` (hence `m ≤ 20952`),
   * `L ≤ 3000 → m < 12574884.79` (hence `m ≤ 12574884`),
   * `2000000001 < m → 88369 ≤ L`,
   * `3621000001 < m → 266345 ≤ L` (and from the atomic external sweep through `3,621,000,001`,
     every nontrivial cycle has length `L ≥ 266,345`).
-/

@[expose] public section

namespace CubeRoot6Map

/-! ## Section 1: Nontrivial Cycles and Basic Properties -/

/-- A nontrivial periodic orbit (cycle) of `T` represented from its least element `m` with
period `L ≥ 1`. Every finite cycle `C ⊂ ℤ_{≥ 1}` with `C ≠ {1, 2}` yields a `NontrivialCycle`
by choosing `m = min C` and `L = |C|`. -/
structure NontrivialCycle where
  /-- Least element of the cycle. -/
  m : ℕ
  /-- Total length (period) `L = a + b`. -/
  L : ℕ
  /-- `m` is positive. -/
  m_pos : 1 ≤ m
  /-- The cycle has positive length. -/
  L_pos : 1 ≤ L
  /-- `T^[L] m = m`. -/
  periodic : T^[L] m = m
  /-- `m` is the minimum value on the orbit. -/
  isMin : ∀ i : ℕ, i < L → m ≤ T^[i] m
  /-- Not the trivial cycle `{1, 2}`. -/
  nontrivial : m ≠ 1 ∧ m ≠ 2

namespace NontrivialCycle

/-- Indices `i < L` at which `T^[i] m` is odd. -/
def oddIndices (C : NontrivialCycle) : Finset ℕ :=
  (Finset.range C.L).filter (fun i => T^[i] C.m % 2 = 1)

/-- Indices `i < L` at which `T^[i] m` is even. -/
def evenIndices (C : NontrivialCycle) : Finset ℕ :=
  (Finset.range C.L).filter (fun i => T^[i] C.m % 2 = 0)

/-- Number of odd steps `a` in the cycle. -/
def a (C : NontrivialCycle) : ℕ := C.oddIndices.card

/-- Number of halvings `b` in the cycle. -/
def b (C : NontrivialCycle) : ℕ := C.evenIndices.card

theorem odd_union_even (C : NontrivialCycle) :
    C.oddIndices ∪ C.evenIndices = Finset.range C.L := by
  ext i
  simp only [oddIndices, evenIndices, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  omega

theorem odd_disjoint_even (C : NontrivialCycle) :
    Disjoint C.oddIndices C.evenIndices := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [oddIndices, evenIndices, Finset.mem_filter] at hi1 hi2
  omega

theorem a_add_b (C : NontrivialCycle) : C.a + C.b = C.L := by
  unfold a b
  rw [← Finset.card_union_of_disjoint C.odd_disjoint_even, C.odd_union_even, Finset.card_range]

theorem iterate_mod (C : NontrivialCycle) (k : ℕ) :
    T^[k] C.m = T^[k % C.L] C.m := by
  have hdiv : k = C.L * (k / C.L) + k % C.L := (Nat.div_add_mod k C.L).symm
  have hmul : ∀ q : ℕ, T^[C.L * q] C.m = C.m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      calc
        T^[C.L * (q + 1)] C.m = T^[C.L + C.L * q] C.m := by ring_nf
        _ = T^[C.L] (T^[C.L * q] C.m) := Function.iterate_add_apply T C.L (C.L * q) C.m
        _ = T^[C.L] C.m := by rw [ih]
        _ = C.m := C.periodic
  calc
    T^[k] C.m = T^[k % C.L + C.L * (k / C.L)] C.m := by
      congr 1; omega
    _ = T^[k % C.L] (T^[C.L * (k / C.L)] C.m) :=
      Function.iterate_add_apply T (k % C.L) (C.L * (k / C.L)) C.m
    _ = T^[k % C.L] C.m := by rw [hmul]

theorem min_le_iterate (C : NontrivialCycle) (k : ℕ) : C.m ≤ T^[k] C.m := by
  rw [C.iterate_mod k]
  exact C.isMin (k % C.L) (Nat.mod_lt k C.L_pos)

theorem m_odd (C : NontrivialCycle) : Odd C.m := by
  rcases Nat.even_or_odd C.m with hev | hodd
  · exfalso
    have hstep : T^[1] C.m = C.m / 2 := by
      simp only [Function.iterate_one]
      exact T_even hev
    have hle : C.m ≤ T^[1] C.m := C.min_le_iterate 1
    rw [hstep] at hle
    have hpos := C.m_pos
    omega
  · exact hodd

theorem three_le_m (C : NontrivialCycle) : 3 ≤ C.m := by
  have hodd := C.m_odd
  have hpos := C.m_pos
  have hne := C.nontrivial.1
  rcases hodd with ⟨k, hk⟩
  omega

theorem a_pos (C : NontrivialCycle) : 1 ≤ C.a := by
  unfold a
  have hmem : 0 ∈ C.oddIndices := by
    simp only [oddIndices, Finset.mem_filter, Finset.mem_range, Function.iterate_zero_apply]
    exact ⟨C.L_pos, Nat.odd_iff.mp C.m_odd⟩
  exact Finset.card_pos.mpr ⟨0, hmem⟩

theorem b_pos (C : NontrivialCycle) : 1 ≤ C.b := by
  by_contra hb
  have hb0 : C.b = 0 := by omega
  have hall_odd : ∀ i : ℕ, i < C.L → Odd (T^[i] C.m) := by
    intro i hi
    have hnot : i ∉ C.evenIndices := by
      intro hmem
      have : 0 < C.evenIndices.card := Finset.card_pos.mpr ⟨i, hmem⟩
      unfold b at hb0
      omega
    simp only [evenIndices, Finset.mem_filter, Finset.mem_range] at hnot
    have hmod : T^[i] C.m % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hmod
  have hinc : ∀ k : ℕ, k ≤ C.L → C.m + k ≤ T^[k] C.m := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ C.L := by omega
      have hprev := ih hk_le
      have hodd_k : Odd (T^[k] C.m) := hall_odd k (by omega)
      have hpos_k : 1 ≤ T^[k] C.m := T_iterate_pos C.m_pos k
      have hgt : T^[k] C.m < T (T^[k] C.m) := T_odd_gt_self hodd_k hpos_k
      rw [Function.iterate_succ_apply']
      omega
  have hL := hinc C.L le_rfl
  rw [C.periodic] at hL
  have := C.L_pos
  omega

theorem not_reachesOne (C : NontrivialCycle) : ¬ ReachesOne C.m := by
  rintro ⟨k, hk⟩
  have hle : C.m ≤ T^[k] C.m := C.min_le_iterate k
  rw [hk] at hle
  have := C.three_le_m
  omega

theorem sweep_lt_m (C : NontrivialCycle) (S : ℕ)
    (hsweep : ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n) : S < C.m := by
  by_contra hle
  push Not at hle
  exact C.not_reachesOne (hsweep C.m C.m_pos hle)

end NontrivialCycle

/-! ## Section 2: Irrationality of `log β / log 2` and Elementary Log Inequality -/

theorem six_pow_ne_two_pow {a b : ℕ} (ha : 1 ≤ a) : 6 ^ a ≠ 2 ^ (3 * b) := by
  intro heq
  have h3dvd : 3 ∣ 6 ^ a := by
    have h1 : 3 ∣ 6 := ⟨2, rfl⟩
    exact dvd_pow h1 (by omega)
  rw [heq] at h3dvd
  have h3dvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd
  omega

theorem mul_log_beta_ne_mul_log_two {a b : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * Real.log beta ≠ (b : ℝ) * Real.log 2 := by
  intro heq
  have h3beta : 3 * Real.log beta = Real.log 6 := by
    have hpow : Real.log (beta ^ 3) = ((3 : ℕ) : ℝ) * Real.log beta := Real.log_pow beta 3
    rw [beta_cube] at hpow
    norm_num at hpow
    linarith
  have hlog : Real.log ((6 ^ a : ℕ) : ℝ) = Real.log ((2 ^ (3 * b) : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow, ← h3beta]
    push_cast
    linarith [heq]
  have h6pos : (0 : ℝ) < (6 ^ a : ℕ) := by positivity
  have h2pos : (0 : ℝ) < (2 ^ (3 * b) : ℕ) := by positivity
  have hreal : ((6 ^ a : ℕ) : ℝ) = ((2 ^ (3 * b) : ℕ) : ℝ) :=
    Real.log_injOn_pos h6pos h2pos hlog
  have hnat : 6 ^ a = 2 ^ (3 * b) := by exact_mod_cast hreal
  exact six_pow_ne_two_pow ha hnat

theorem abs_log_one_add_lt {t δ : ℝ} (hδ1 : δ < 1) (ht : |t| < δ) :
    |Real.log (1 + t)| < -Real.log (1 - δ) := by
  have htabs : 0 ≤ |t| := abs_nonneg t
  have h1mt : 0 < 1 - |t| := by linarith
  have h1md : 0 < 1 - δ := by linarith
  have h1pt : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have h1pat : 0 < 1 + |t| := by linarith
  have hprod_le : (1 - |t|) * (1 + |t|) ≤ 1 := by
    have : (1 - |t|) * (1 + |t|) = 1 - t ^ 2 := by
      calc
        (1 - |t|) * (1 + |t|) = 1 - |t| ^ 2 := by ring
        _ = 1 - t ^ 2 := by rw [sq_abs]
    nlinarith [sq_nonneg t]
  have hlog_sum : Real.log (1 - |t|) + Real.log (1 + |t|) ≤ 0 := by
    rw [← Real.log_mul h1mt.ne' h1pat.ne']
    exact Real.log_nonpos (by positivity) hprod_le
  have hle_neg_abs : |Real.log (1 + t)| ≤ -Real.log (1 - |t|) := by
    rw [abs_le]
    constructor
    · have h1 : 1 - |t| ≤ 1 + t := by linarith [neg_abs_le t]
      have h2 : Real.log (1 - |t|) ≤ Real.log (1 + t) := Real.log_le_log h1mt h1
      linarith
    · have h1 : 1 + t ≤ 1 + |t| := by linarith [le_abs_self t]
      have h2 : Real.log (1 + t) ≤ Real.log (1 + |t|) := Real.log_le_log h1pt h1
      linarith
  have hstrict : Real.log (1 - δ) < Real.log (1 - |t|) :=
    Real.log_lt_log h1md (by linarith)
  linarith

/-! ## Section 3: Theorem 4 — Cycle-Length Lower-Bound Inequality -/

/-- Exact telescoping log identity around any nontrivial cycle `C`:
`b log 2 - a log β = ∑_{0 ≤ i < L, T^[i] m odd} log (1 + e(T^[i] m) / (β T^[i] m))`. -/
theorem cycle_log_sum_identity (C : NontrivialCycle) :
    (C.b : ℝ) * Real.log 2 - (C.a : ℝ) * Real.log beta =
      ∑ i ∈ C.oddIndices, Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ))) := by
  have hbpos := beta_pos
  have htele :
      ∑ i ∈ Finset.range C.L, (Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ)) = 0 := by
    rw [Finset.sum_range_sub (fun i => Real.log (T^[i] C.m : ℝ)) C.L]
    simp [C.periodic]
  have hsplit :
      ∑ i ∈ Finset.range C.L, (Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ)) =
        (∑ i ∈ C.oddIndices, (Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ))) +
        (∑ i ∈ C.evenIndices, (Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ))) := by
    rw [← Finset.sum_union C.odd_disjoint_even, C.odd_union_even]
  have heven_sum :
      ∑ i ∈ C.evenIndices, (Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ)) =
        -(C.b : ℝ) * Real.log 2 := by
    have hterm : ∀ i ∈ C.evenIndices,
        Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ) = -Real.log 2 := by
      intro i hi
      simp only [NontrivialCycle.evenIndices, Finset.mem_filter] at hi
      have hev : Even (T^[i] C.m) := Nat.even_iff.mpr hi.2
      have hpos : (0 : ℝ) < (T^[i] C.m : ℝ) := by
        have := T_iterate_pos C.m_pos i
        positivity
      have hstep : T^[i + 1] C.m = T^[i] C.m / 2 := by
        rw [Function.iterate_succ_apply', T_even hev]
      have h2mul : 2 * (T^[i + 1] C.m) = T^[i] C.m := by
        rw [hstep]; rcases hev with ⟨k, hk⟩; omega
      have hcast : (2 : ℝ) * (T^[i + 1] C.m : ℝ) = (T^[i] C.m : ℝ) := by exact_mod_cast h2mul
      have hnextpos : (0 : ℝ) < (T^[i + 1] C.m : ℝ) := by
        have := T_iterate_pos C.m_pos (i + 1)
        positivity
      rw [← hcast, Real.log_mul (by norm_num) hnextpos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    unfold NontrivialCycle.b
    ring
  have hodd_sum :
      ∑ i ∈ C.oddIndices, (Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ)) =
        (C.a : ℝ) * Real.log beta +
          ∑ i ∈ C.oddIndices, Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ))) := by
    have hterm : ∀ i ∈ C.oddIndices,
        Real.log (T^[i + 1] C.m : ℝ) - Real.log (T^[i] C.m : ℝ) =
          Real.log beta + Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ))) := by
      intro i hi
      set x := T^[i] C.m
      have hxpos : (0 : ℝ) < (x : ℝ) := by
        have := T_iterate_pos C.m_pos i
        positivity
      have hbx : (0 : ℝ) < beta * (x : ℝ) := by positivity
      have hnext : (T^[i + 1] C.m : ℝ) = beta * (x : ℝ) * (1 + err x / (beta * (x : ℝ))) := by
        rw [Function.iterate_succ_apply', T_odd_eq_beta_mul_add_err x]
        field_simp [hbx.ne']
      have h1pos : 0 < 1 + err x / (beta * (x : ℝ)) := by
        have hnp : (0 : ℝ) < (T^[i + 1] C.m : ℝ) := by
          have := T_iterate_pos C.m_pos (i + 1)
          positivity
        rw [hnext] at hnp
        exact pos_of_mul_pos_right hnp hbx.le
      rw [hnext, Real.log_mul hbx.ne' h1pos.ne', Real.log_mul hbpos.ne' hxpos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  linarith

/-- Core logarithmic bound in Theorem 4:
`|a log β - b log 2| < -a log (1 - 1 / (2 β m))`. -/
theorem cycle_abs_log_diff_lt (C : NontrivialCycle) :
    |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| <
      -(C.a : ℝ) * Real.log (1 - 1 / (2 * beta * (C.m : ℝ))) := by
  have hbpos := beta_pos
  have hm3 : (3 : ℝ) ≤ (C.m : ℝ) := by exact_mod_cast C.three_le_m
  have hδ1 : 1 / (2 * beta * (C.m : ℝ)) < 1 := by
    have hden : 1 < 2 * beta * (C.m : ℝ) := by nlinarith [one_lt_beta]
    rw [div_lt_one (by positivity)]
    exact hden
  have hid := cycle_log_sum_identity C
  have habs_eq :
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| =
        |∑ i ∈ C.oddIndices, Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ)))| := by
    rw [← abs_neg, show -((C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2) =
      (C.b : ℝ) * Real.log 2 - (C.a : ℝ) * Real.log beta by ring, hid]
  rw [habs_eq]
  have htri :
      |∑ i ∈ C.oddIndices, Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ)))| ≤
        ∑ i ∈ C.oddIndices, |Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ)))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hnonempty : C.oddIndices.Nonempty := Finset.card_pos.mp C.a_pos
  have hsum_lt :
      ∑ i ∈ C.oddIndices, |Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ)))| <
        ∑ _i ∈ C.oddIndices, (-Real.log (1 - 1 / (2 * beta * (C.m : ℝ)))) := by
    apply Finset.sum_lt_sum_of_nonempty hnonempty
    intro i hi
    simp only [NontrivialCycle.oddIndices, Finset.mem_filter] at hi
    have hodd : Odd (T^[i] C.m) := Nat.odd_iff.mpr hi.2
    have hpos_i : 1 ≤ T^[i] C.m := T_iterate_pos C.m_pos i
    have hge_m : (C.m : ℝ) ≤ (T^[i] C.m : ℝ) := by exact_mod_cast C.isMin i (Finset.mem_range.mp hi.1)
    have herr : |err (T^[i] C.m)| < 1 / 2 := abs_err_lt_half hodd hpos_i
    have ht_lt : |err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ))| < 1 / (2 * beta * (C.m : ℝ)) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < beta * (T^[i] C.m : ℝ))]
      have h1 : |err (T^[i] C.m)| / (beta * (T^[i] C.m : ℝ)) <
          (1 / 2) / (beta * (T^[i] C.m : ℝ)) := by
        exact div_lt_div_of_pos_right herr (by positivity)
      have h2 : (1 / 2) / (beta * (T^[i] C.m : ℝ)) ≤ 1 / (2 * beta * (C.m : ℝ)) := by
        rw [div_div]
        have hmul : 2 * (beta * (C.m : ℝ)) ≤ 2 * (beta * (T^[i] C.m : ℝ)) := by nlinarith
        have hden1 : 0 < 2 * (beta * (C.m : ℝ)) := by positivity
        have := one_div_le_one_div_of_le hden1 hmul
        simpa [mul_assoc] using this
      linarith
    exact abs_log_one_add_lt hδ1 ht_lt
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  unfold NontrivialCycle.a
  linarith

/-- **Theorem 4 (Equation 1 — Cycle-Length Lower-Bound Inequality):**
For every nontrivial cycle `C` with least element `m`, `a` odd steps, and `b` halvings:
`m < 1 / (2 β (1 - exp (-|a log β - b log 2| / a)))`. -/
theorem cycle_min_lt_bound (C : NontrivialCycle) :
    (C.m : ℝ) <
      1 / (2 * beta * (1 - Real.exp (-|(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)))) := by
  have hbpos := beta_pos
  have ha_pos : (0 : ℝ) < (C.a : ℝ) := by exact_mod_cast C.a_pos
  have hm_pos : (0 : ℝ) < (C.m : ℝ) := by exact_mod_cast C.m_pos
  have h1md : 0 < 1 - 1 / (2 * beta * (C.m : ℝ)) := by
    have hm3 : (3 : ℝ) ≤ (C.m : ℝ) := by exact_mod_cast C.three_le_m
    have hden : 1 < 2 * beta * (C.m : ℝ) := by nlinarith [one_lt_beta]
    have : 1 / (2 * beta * (C.m : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hden
    linarith
  have hlt := cycle_abs_log_diff_lt C
  set D := |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2|
  have hDpos : 0 < D := abs_pos.mpr (sub_ne_zero.mpr (mul_log_beta_ne_mul_log_two C.a_pos))
  have hlog_lt : Real.log (1 - 1 / (2 * beta * (C.m : ℝ))) < -D / (C.a : ℝ) := by
    rw [lt_div_iff₀ ha_pos]
    linarith
  have hexp_lt : 1 - 1 / (2 * beta * (C.m : ℝ)) < Real.exp (-D / (C.a : ℝ)) := by
    rw [← Real.exp_log h1md]
    exact Real.exp_lt_exp.mpr hlog_lt
  have h1me_pos : 0 < 1 - Real.exp (-D / (C.a : ℝ)) := by
    have hneg : -D / (C.a : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hDpos) ha_pos
    have : Real.exp (-D / (C.a : ℝ)) < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have hsub : 1 - Real.exp (-D / (C.a : ℝ)) < 1 / (2 * beta * (C.m : ℝ)) := by linarith
  have hmul : (C.m : ℝ) * (2 * beta * (1 - Real.exp (-D / (C.a : ℝ)))) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * beta * (C.m : ℝ))).mp hsub
    linarith
  exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * beta * (1 - Real.exp (-D / (C.a : ℝ))))).mpr hmul

/-- **Theorem 4 (Equation 2 — Sweep Consequence):**
If every integer `1 ≤ n ≤ S` reaches `1` (`S ≥ 1`), then any nontrivial cycle `C` has `S < C.m`
and `|a log β - b log 2| < -a log (1 - 1 / (2 β S))`. -/
theorem cycle_diff_lt_of_sweep (C : NontrivialCycle) (S : ℕ) (hS : 1 ≤ S)
    (hsweep : ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n) :
    S < C.m ∧
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| <
        -(C.a : ℝ) * Real.log (1 - 1 / (2 * beta * (S : ℝ))) := by
  have hSm : S < C.m := C.sweep_lt_m S hsweep
  refine ⟨hSm, ?_⟩
  have hbpos := beta_pos
  have ha_pos : (0 : ℝ) < (C.a : ℝ) := by exact_mod_cast C.a_pos
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSm_real : (S : ℝ) < (C.m : ℝ) := by exact_mod_cast hSm
  have h1mS : 0 < 1 - 1 / (2 * beta * (S : ℝ)) := by
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hden : 1 < 2 * beta * (S : ℝ) := by nlinarith [one_lt_beta]
    have : 1 / (2 * beta * (S : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hden
    linarith
  have hfrac : 1 / (2 * beta * (C.m : ℝ)) < 1 / (2 * beta * (S : ℝ)) := by
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hlog_mono :
      Real.log (1 - 1 / (2 * beta * (S : ℝ))) < Real.log (1 - 1 / (2 * beta * (C.m : ℝ))) :=
    Real.log_lt_log h1mS (by linarith)
  have h1 := cycle_abs_log_diff_lt C
  nlinarith

/-- Elementary upper bound `1 / (1 - exp (-u)) ≤ 1 / u + 1` for `u > 0`, obtained from
`1 + u ≤ exp u`. -/
theorem inv_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) ≤ 1 / u + 1 := by
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have h1me_pos : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    linarith
  have hrew : 1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
  rw [div_le_iff₀ h1me_pos, hrew]
  have h1 : 1 / u + 1 = (1 + u) / u := by field_simp [hu.ne']
  rw [h1]
  have hle : u * Real.exp u ≤ (1 + u) * (Real.exp u - 1) := by nlinarith
  rw [div_mul_div_comm, le_div_iff₀ (by positivity : 0 < u * Real.exp u)]
  linarith

/-- Tighter second-order bound `exp (-u) ≤ 1 - u + u^2 / 2` for `u ≥ 0`. -/
theorem exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_cont : ContinuousOn g (Set.Icc 0 u) := by
    unfold g; fun_prop
  have hg_deriv : ∀ t ∈ Set.Ioo 0 u, 0 ≤ deriv g t := by
    intro t ht
    have hd : HasDerivAt g (t - 1 + Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          simpa using this
        exact ha.fun_add hb
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        change HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * -1) t at this
        convert this using 1; ring
      have := h1.fun_sub h2
      convert this using 1
      ring
    rw [hd.deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hmono : MonotoneOn g (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hg_cont
      (fun t ht => by
        have h1 : DifferentiableAt ℝ g t := by unfold g; fun_prop
        exact h1.differentiableWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hg_deriv t ht)
  have h0u := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  simp only [g, neg_zero, Real.exp_zero] at h0u
  linarith

/-- Non-nearest-`b` bound from the proof of Theorem 4:
if `|a log β - b log 2| ≥ log 2 / 2`, then `m < a / (β log 2) + 1 / (2 β)`. -/
theorem cycle_non_nearest_bound (C : NontrivialCycle)
    (hfar : Real.log 2 / 2 ≤ |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2|) :
    (C.m : ℝ) < (C.a : ℝ) / (beta * Real.log 2) + 1 / (2 * beta) := by
  have hbpos := beta_pos
  have ha_pos : (0 : ℝ) < (C.a : ℝ) := by exact_mod_cast C.a_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)
  have hu_ge : Real.log 2 / (2 * (C.a : ℝ)) ≤ u := by
    unfold u
    rw [div_le_div_iff₀ (by positivity) ha_pos]
    nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have h1 := cycle_min_lt_bound C
  have h2 : 1 / (1 - Real.exp (-u)) ≤ 1 / u + 1 := inv_one_sub_exp_neg_le hu_pos
  have h3 : 1 / u ≤ 2 * (C.a : ℝ) / Real.log 2 := by
    rw [div_le_div_iff₀ hu_pos hlog2]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C.a : ℝ))).mp hu_ge
    linarith
  have h4 :
      1 / (2 * beta * (1 - Real.exp (-u))) = (1 / (2 * beta)) * (1 / (1 - Real.exp (-u))) := by
    rw [one_div_mul_one_div]
  have h5 : (1 / (2 * beta)) * (1 / (1 - Real.exp (-u))) ≤
      (1 / (2 * beta)) * (2 * (C.a : ℝ) / Real.log 2 + 1) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : (1 / (2 * beta)) * (2 * (C.a : ℝ) / Real.log 2 + 1) =
      (C.a : ℝ) / (beta * Real.log 2) + 1 / (2 * beta) := by
    field_simp [hbpos.ne', hlog2.ne']
  have hrew : -|(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) = -u := by
    unfold u; ring
  rw [hrew] at h1
  linarith

/-! ## Section 4: High-Precision Pure-Kernel Bounds on `log 2`, `log 3`, `log β`, and `β` -/

/-- Partial sum `2 ∑_{k=0}^{N-1} x^(2k+1) / (2k+1)` of `log ((1 + x) / (1 - x))`. -/
noncomputable def atanhPartial (N : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

private theorem hasDerivAt_atanhPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhPartial N) (2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
  unfold atanhPartial
  have hsum :
      HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (t ^ (2 * k)) t := by
      intro k _
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hp := (hasDerivAt_pow (2 * k + 1) t).div_const (2 * (k : ℝ) + 1)
      convert hp using 1
      push_cast
      field_simp [hne]
    simpa using HasDerivAt.fun_sum hterm
  exact hsum.const_mul 2

private theorem geom_sum_sq (N : ℕ) (t : ℝ) :
    (1 - t ^ 2) * ∑ k ∈ Finset.range N, t ^ (2 * k) = 1 - t ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Pure-kernel two-sided Taylor bound for `log ((1 + x) / (1 - x))` on `0 ≤ x < 1`:
`atanhPartial N x ≤ log ((1 + x)/(1 - x)) ≤ atanhPartial N x + 2 x^(2N+1) / ((2N+1)(1 - x^2))`. -/
theorem log_one_add_div_one_sub_bounds (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    atanhPartial N x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        atanhPartial N x + 2 * x ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2)) := by
  have hlog_deriv : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y)) (2 / (1 - t) ^ 2) t := by
      have ha : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      have hb : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert ha.fun_div hb h1mt.ne' using 1
      ring
    have hl := hq.log (div_pos h1pt h1mt).ne'
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    convert hl using 1
    field_simp [h1pt.ne', h1mt.ne', h1mt2]
    ring
  -- Lower bound: f(t) = log((1+t)/(1-t)) - atanhPartial N t is monotone on [0, x]
  have hlow : atanhPartial N x ≤ Real.log ((1 + x) / (1 - x)) := by
    let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhPartial N t
    have hf_hasDeriv : ∀ t ∈ Set.Icc 0 x,
        HasDerivAt f (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      have hd := (hlog_deriv t ht).sub (hasDerivAt_atanhPartial N t)
      convert hd using 1
      have hgs := geom_sum_sq N t
      field_simp [h1mt2.ne']
      linarith
    have hf_cont : ContinuousOn f (Set.Icc 0 x) :=
      fun t ht => (hf_hasDeriv t ht).continuousAt.continuousWithinAt
    have hmono : MonotoneOn f (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hf_cont
        (fun t ht => (hf_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Icc 0 x := interior_subset ht
          rw [(hf_hasDeriv t ht').deriv]
          have ht0 : 0 ≤ t := ht'.1
          have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, lt_of_le_of_lt ht'.2 hx1]
          positivity)
    have h0x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    have hf0 : f 0 = 0 := by
      simp [f, atanhPartial]
    rw [hf0] at h0x
    linarith [h0x]
  -- Upper bound: g(t) = atanhPartial N t + 2 t^(2N+1) / ((2N+1)(1 - x^2)) - log((1+t)/(1-t))
  have hhigh :
      Real.log ((1 + x) / (1 - x)) ≤
        atanhPartial N x + 2 * x ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2)) := by
    let g : ℝ → ℝ := fun t =>
      atanhPartial N t + 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2)) -
        Real.log ((1 + t) / (1 - t))
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
    have h2N1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hg_hasDeriv : ∀ t ∈ Set.Icc 0 x,
        HasDerivAt g (2 * t ^ (2 * N) * (1 / (1 - x ^ 2) - 1 / (1 - t ^ 2))) t := by
      intro t ht
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_of_le_of_lt ht.2 hx1]
      have hr : HasDerivAt
          (fun y : ℝ => 2 * y ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2)))
          (2 * t ^ (2 * N) / (1 - x ^ 2)) t := by
        have hp := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const
          ((2 * (N : ℝ) + 1) * (1 - x ^ 2))
        convert hp using 1
        push_cast
        field_simp [h2N1, h1mx2.ne']
      have hd := ((hasDerivAt_atanhPartial N t).fun_add hr).fun_sub (hlog_deriv t ht)
      convert hd using 1
      have hgs := geom_sum_sq N t
      field_simp [h1mx2.ne', h1mt2.ne']
      have hpow : t ^ (2 * N) = t ^ (N * 2) := by rw [mul_comm]
      rw [hpow] at hgs
      linear_combination -(1 - x ^ 2) * hgs
    have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
      fun t ht => (hg_hasDeriv t ht).continuousAt.continuousWithinAt
    have hmono : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg_cont
        (fun t ht => (hg_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Icc 0 x := interior_subset ht
          rw [(hg_hasDeriv t ht').deriv]
          have ht0 : 0 ≤ t := ht'.1
          have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, lt_of_le_of_lt ht'.2 hx1]
          have hle : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
          have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - x ^ 2) :=
            one_div_le_one_div_of_le h1mx2 hle
          have hdiff : 0 ≤ 1 / (1 - x ^ 2) - 1 / (1 - t ^ 2) := by linarith
          positivity)
    have h0x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    have hg0 : g 0 = 0 := by
      simp [g, atanhPartial]
    rw [hg0] at h0x
    linarith [h0x]
  exact ⟨hlow, hhigh⟩

private theorem log_two_identity :
    Real.log 2 = 7 * Real.log (16 / 15) + 5 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
  have hprod : (2 : ℝ) = (16 / 15 : ℝ) ^ 7 * (25 / 24 : ℝ) ^ 5 * (81 / 80 : ℝ) ^ 3 := by norm_num
  conv_lhs => rw [hprod]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem log_three_identity :
    Real.log 3 = 11 * Real.log (16 / 15) + 8 * Real.log (25 / 24) + 5 * Real.log (81 / 80) := by
  have hprod : (3 : ℝ) = (16 / 15 : ℝ) ^ 11 * (25 / 24 : ℝ) ^ 8 * (81 / 80 : ℝ) ^ 5 := by norm_num
  conv_lhs => rw [hprod]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_two_bounds :
    (693147180559945309417 : ℝ) / 10 ^ 21 ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945309418 : ℝ) / 10 ^ 21 := by
  have ha := log_one_add_div_one_sub_bounds 7 (x := (1 : ℝ) / 31) (by norm_num) (by norm_num)
  have hb := log_one_add_div_one_sub_bounds 7 (x := (1 : ℝ) / 49) (by norm_num) (by norm_num)
  have hc := log_one_add_div_one_sub_bounds 6 (x := (1 : ℝ) / 161) (by norm_num) (by norm_num)
  have h16 : ((1 : ℝ) + 1 / 31) / (1 - 1 / 31) = 16 / 15 := by norm_num
  have h25 : ((1 : ℝ) + 1 / 49) / (1 - 1 / 49) = 25 / 24 := by norm_num
  have h81 : ((1 : ℝ) + 1 / 161) / (1 - 1 / 161) = 81 / 80 := by norm_num
  rw [h16] at ha
  rw [h25] at hb
  rw [h81] at hc
  rw [log_two_identity]
  unfold atanhPartial at ha hb hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha hb hc
  constructor <;> linarith

theorem log_three_bounds :
    (1098612288668109691395 : ℝ) / 10 ^ 21 ≤ Real.log 3 ∧
      Real.log 3 ≤ (1098612288668109691396 : ℝ) / 10 ^ 21 := by
  have ha := log_one_add_div_one_sub_bounds 7 (x := (1 : ℝ) / 31) (by norm_num) (by norm_num)
  have hb := log_one_add_div_one_sub_bounds 7 (x := (1 : ℝ) / 49) (by norm_num) (by norm_num)
  have hc := log_one_add_div_one_sub_bounds 6 (x := (1 : ℝ) / 161) (by norm_num) (by norm_num)
  have h16 : ((1 : ℝ) + 1 / 31) / (1 - 1 / 31) = 16 / 15 := by norm_num
  have h25 : ((1 : ℝ) + 1 / 49) / (1 - 1 / 49) = 25 / 24 := by norm_num
  have h81 : ((1 : ℝ) + 1 / 161) / (1 - 1 / 161) = 81 / 80 := by norm_num
  rw [h16] at ha
  rw [h25] at hb
  rw [h81] at hc
  rw [log_three_identity]
  unfold atanhPartial at ha hb hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha hb hc
  constructor <;> linarith

theorem log_beta_eq : Real.log beta = (Real.log 2 + Real.log 3) / 3 := by
  have h3 : 3 * Real.log beta = Real.log 6 := by
    have hpow : Real.log (beta ^ 3) = ((3 : ℕ) : ℝ) * Real.log beta := Real.log_pow beta 3
    rw [beta_cube] at hpow
    norm_num at hpow
    linarith
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

theorem log_beta_bounds :
    (1791759469228055000812 : ℝ) / (3 * 10 ^ 21) ≤ Real.log beta ∧
      Real.log beta ≤ (1791759469228055000814 : ℝ) / (3 * 10 ^ 21) := by
  rw [log_beta_eq]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  constructor <;> linarith

theorem beta_tight_bounds :
    (1817120592832 : ℝ) / 10 ^ 12 < beta ∧ beta < (1817120592833 : ℝ) / 10 ^ 12 := by
  have hb := beta_pos
  have hc := beta_cube
  constructor
  · by_contra h; push Not at h
    have : beta ^ 3 ≤ ((1817120592832 : ℝ) / 10 ^ 12) ^ 3 := by gcongr
    rw [hc] at this; norm_num at this
  · by_contra h; push Not at h
    have : ((1817120592833 : ℝ) / 10 ^ 12) ^ 3 ≤ beta ^ 3 := by gcongr
    rw [hc] at this; norm_num at this

/-! ## Section 5: Master Unimodular Cycle-Floor Theorem -/

/-- **Master Unimodular Lattice Theorem:**
Let `(q₀, p₀)` and `(q₁, p₁)` have natural coordinates with `q₀, q₁ ≥ 1` and form a
unimodular basis of `ℤ²` (`|q₀ p₁ - p₀ q₁| = 1`). Suppose the linear forms
`Δ₀ = q₀ log β - p₀ log 2` and `Δ₁ = q₁ log β - p₁ log 2` have opposite signs, and let
`c : ℕ` satisfy `c * |Δ₁| < |Δ₀|`. Then for all `a, b : ℕ` with `a ≥ 1` and
`a + b < (q₀ + p₀) + (c + 1) * (q₁ + p₁)`:
`|a log β - b log 2| / a ≥ min (|Δ₀| / q₀) (min (|Δ₁| / q₁) ((|Δ₀| - c * |Δ₁|) / (q₀ + c * q₁)))`. -/
theorem unimodular_linear_form_lower_bound
    (q₀ p₀ q₁ p₁ c : ℕ) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hdet : (q₀ : ℤ) * (p₁ : ℤ) - (p₀ : ℤ) * (q₁ : ℤ) = 1 ∨
            (q₀ : ℤ) * (p₁ : ℤ) - (p₀ : ℤ) * (q₁ : ℤ) = -1)
    (hsign : ((q₀ : ℝ) * Real.log beta - (p₀ : ℝ) * Real.log 2) *
             ((q₁ : ℝ) * Real.log beta - (p₁ : ℝ) * Real.log 2) < 0)
    (hc : (c : ℝ) * |(q₁ : ℝ) * Real.log beta - (p₁ : ℝ) * Real.log 2| <
          |(q₀ : ℝ) * Real.log beta - (p₀ : ℝ) * Real.log 2|)
    (a b : ℕ) (ha : 1 ≤ a) (hL : a + b < (q₀ + p₀) + (c + 1) * (q₁ + p₁)) :
    min (|(q₀ : ℝ) * Real.log beta - (p₀ : ℝ) * Real.log 2| / (q₀ : ℝ))
      (min (|(q₁ : ℝ) * Real.log beta - (p₁ : ℝ) * Real.log 2| / (q₁ : ℝ))
        ((|(q₀ : ℝ) * Real.log beta - (p₀ : ℝ) * Real.log 2| -
            (c : ℝ) * |(q₁ : ℝ) * Real.log beta - (p₁ : ℝ) * Real.log 2|) /
          ((q₀ : ℝ) + (c : ℝ) * (q₁ : ℝ)))) ≤
      |(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ) := by
  set Δ₀ := (q₀ : ℝ) * Real.log beta - (p₀ : ℝ) * Real.log 2
  set Δ₁ := (q₁ : ℝ) * Real.log beta - (p₁ : ℝ) * Real.log 2
  set A := |Δ₀|
  set B := |Δ₁|
  have hApos : 0 < A := by
    have : Δ₀ ≠ 0 := fun h => by rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign
    exact abs_pos.mpr this
  have hBpos : 0 < B := by
    have : Δ₁ ≠ 0 := fun h => by rw [h, mul_zero] at hsign; exact lt_irrefl 0 hsign
    exact abs_pos.mpr this
  have hq₀p : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hq₁p : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  -- Express (a, b) = u (q₀, p₀) + v (q₁, p₁) in ℤ² using unimodularity
  obtain ⟨u, v, huv_a, huv_b⟩ :
      ∃ u v : ℤ, (a : ℤ) = u * q₀ + v * q₁ ∧ (b : ℤ) = u * p₀ + v * p₁ := by
    rcases hdet with h1 | h1
    · refine ⟨(a : ℤ) * p₁ - (b : ℤ) * q₁, -(a : ℤ) * p₀ + (b : ℤ) * q₀, ?_, ?_⟩
      · linear_combination -(a : ℤ) * h1
      · linear_combination -(b : ℤ) * h1
    · refine ⟨-((a : ℤ) * p₁ - (b : ℤ) * q₁), -(-(a : ℤ) * p₀ + (b : ℤ) * q₀), ?_, ?_⟩
      · linear_combination (a : ℤ) * h1
      · linear_combination (b : ℤ) * h1
  have ha_real : (a : ℝ) = (u : ℝ) * (q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ) := by exact_mod_cast huv_a
  have hΔ_real : (a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2 = (u : ℝ) * Δ₀ + (v : ℝ) * Δ₁ := by
    have hb_real : (b : ℝ) = (u : ℝ) * (p₀ : ℝ) + (v : ℝ) * (p₁ : ℝ) := by exact_mod_cast huv_b
    rw [ha_real, hb_real]; unfold Δ₀ Δ₁; ring
  rw [hΔ_real]
  -- Helper: opposite signs of Δ₀ and Δ₁ imply |x * Δ₀ + y * Δ₁| equals |x|A + |y|B when xy ≤ 0,
  -- and ||x|A - |y|B| when xy ≥ 0
  have hsame : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x * Δ₀ - y * Δ₁| = x * A + y * B := by
    intro x y hx hy
    rcases mul_neg_iff.mp hsign with ⟨h0p, h1n⟩ | ⟨h0n, h1p⟩
    · have hA : A = Δ₀ := abs_of_pos h0p
      have hB : B = -Δ₁ := abs_of_neg h1n
      rw [hA, hB]
      have hnn : 0 ≤ x * Δ₀ - y * Δ₁ := by nlinarith
      rw [abs_of_nonneg hnn]; ring
    · have hA : A = -Δ₀ := abs_of_neg h0n
      have hB : B = Δ₁ := abs_of_pos h1p
      rw [hA, hB]
      have hnp : x * Δ₀ - y * Δ₁ ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnp]; ring
  have hopp : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y * B ≤ x * A → |x * Δ₀ + y * Δ₁| = x * A - y * B := by
    intro x y hx hy hge
    rcases mul_neg_iff.mp hsign with ⟨h0p, h1n⟩ | ⟨h0n, h1p⟩
    · have hA : A = Δ₀ := abs_of_pos h0p
      have hB : B = -Δ₁ := abs_of_neg h1n
      rw [hA, hB] at hge ⊢
      have hnn : 0 ≤ x * Δ₀ + y * Δ₁ := by linarith
      rw [abs_of_nonneg hnn]; ring
    · have hA : A = -Δ₀ := abs_of_neg h0n
      have hB : B = Δ₁ := abs_of_pos h1p
      rw [hA, hB] at hge ⊢
      have hnp : x * Δ₀ + y * Δ₁ ≤ 0 := by linarith
      rw [abs_of_nonpos hnp]; ring
  -- Split on the signs of u and v
  by_cases hu : u ≤ 0
  · by_cases hv : v ≤ 0
    · exfalso
      have : (a : ℤ) ≤ 0 := by nlinarith
      omega
    · push Not at hv
      -- u ≤ 0, v > 0
      have hu_neg : (0 : ℝ) ≤ -(u : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hu
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
      have habs : |(u : ℝ) * Δ₀ + (v : ℝ) * Δ₁| = -(u : ℝ) * A + (v : ℝ) * B := by
        have : (u : ℝ) * Δ₀ + (v : ℝ) * Δ₁ = -((-(u : ℝ)) * Δ₀ - (v : ℝ) * Δ₁) := by ring
        rw [this, abs_neg, hsame (-(u : ℝ)) (v : ℝ) hu_neg hv_pos.le]
      have ha_le : (a : ℝ) ≤ (v : ℝ) * (q₁ : ℝ) := by
        rw [ha_real]
        have hu_le : (u : ℝ) ≤ 0 := by exact_mod_cast hu
        nlinarith
      have hbound : B / (q₁ : ℝ) ≤ |(u : ℝ) * Δ₀ + (v : ℝ) * Δ₁| / (a : ℝ) := by
        rw [habs, div_le_div_iff₀ hq₁p hap]
        have h1 : B * (a : ℝ) ≤ B * ((v : ℝ) * (q₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_le hBpos.le
        have h2 : 0 ≤ -(u : ℝ) * A * (q₁ : ℝ) := by positivity
        linarith
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hbound)
  · push Not at hu
    by_cases hv : v ≤ 0
    · -- u > 0, v ≤ 0
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      have hv_neg : (0 : ℝ) ≤ -(v : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hv
      have habs : |(u : ℝ) * Δ₀ + (v : ℝ) * Δ₁| = (u : ℝ) * A + (-(v : ℝ)) * B := by
        have : (u : ℝ) * Δ₀ + (v : ℝ) * Δ₁ = (u : ℝ) * Δ₀ - (-(v : ℝ)) * Δ₁ := by ring
        rw [this, hsame (u : ℝ) (-(v : ℝ)) hu_pos.le hv_neg]
      have ha_le : (a : ℝ) ≤ (u : ℝ) * (q₀ : ℝ) := by
        rw [ha_real]
        have hv_le : (v : ℝ) ≤ 0 := by exact_mod_cast hv
        nlinarith
      have hbound : A / (q₀ : ℝ) ≤ |(u : ℝ) * Δ₀ + (v : ℝ) * Δ₁| / (a : ℝ) := by
        rw [habs, div_le_div_iff₀ hq₀p hap]
        have h1 : A * (a : ℝ) ≤ A * ((u : ℝ) * (q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_le hApos.le
        have h2 : 0 ≤ -(v : ℝ) * B * (q₀ : ℝ) := by positivity
        linarith
      exact le_trans (min_le_left _ _) hbound
    · push Not at hv
      -- u ≥ 1 and v ≥ 1: from a + b < (q₀ + p₀) + (c + 1)(q₁ + p₁) we get v ≤ c!
      have hv_le_c : v ≤ (c : ℤ) := by
        have hL_int : u * ((q₀ : ℤ) + p₀) + v * ((q₁ : ℤ) + p₁) <
            ((q₀ : ℤ) + p₀) + ((c : ℤ) + 1) * ((q₁ : ℤ) + p₁) := by
          have hsum : (a : ℤ) + (b : ℤ) = u * ((q₀ : ℤ) + p₀) + v * ((q₁ : ℤ) + p₁) := by
            linarith
          have hL' : (a : ℤ) + (b : ℤ) < ((q₀ : ℤ) + p₀) + ((c : ℤ) + 1) * ((q₁ : ℤ) + p₁) := by
            exact_mod_cast hL
          linarith
        have h1 : (q₀ : ℤ) + p₀ ≤ u * ((q₀ : ℤ) + p₀) := by nlinarith
        have h2 : v * ((q₁ : ℤ) + p₁) < ((c : ℤ) + 1) * ((q₁ : ℤ) + p₁) := by linarith
        have hqp1 : (0 : ℤ) < (q₁ : ℤ) + p₁ := by omega
        nlinarith
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      have hvc : (v : ℝ) ≤ (c : ℝ) := by exact_mod_cast hv_le_c
      have hvB_lt_A : (v : ℝ) * B < A := by nlinarith
      have habs : |(u : ℝ) * Δ₀ + (v : ℝ) * Δ₁| = (u : ℝ) * A - (v : ℝ) * B :=
        hopp (u : ℝ) (v : ℝ) (by linarith) (by linarith) (by nlinarith)
      -- Monotonicity in u ≥ 1 and v ≤ c:
      -- (u A - v B) / (u q₀ + v q₁) ≥ (A - v B) / (q₀ + v q₁) ≥ (A - c B) / (q₀ + c q₁)
      have hden_v : 0 < (q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ) := by positivity
      have hden_c : 0 < (q₀ : ℝ) + (c : ℝ) * (q₁ : ℝ) := by positivity
      have hstep1 :
          (A - (v : ℝ) * B) / ((q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ)) ≤
            |(u : ℝ) * Δ₀ + (v : ℝ) * Δ₁| / (a : ℝ) := by
        rw [habs, div_le_div_iff₀ hden_v hap, ha_real]
        have hdiff_id :
            ((u : ℝ) * A - (v : ℝ) * B) * ((q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ)) -
              (A - (v : ℝ) * B) * ((u : ℝ) * (q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ)) =
            ((u : ℝ) - 1) * (v : ℝ) * (A * (q₁ : ℝ) + B * (q₀ : ℝ)) := by ring
        have hnn : 0 ≤ ((u : ℝ) - 1) * (v : ℝ) * (A * (q₁ : ℝ) + B * (q₀ : ℝ)) := by
          have : 0 ≤ (u : ℝ) - 1 := by linarith
          positivity
        linarith
      have hstep2 :
          (A - (c : ℝ) * B) / ((q₀ : ℝ) + (c : ℝ) * (q₁ : ℝ)) ≤
            (A - (v : ℝ) * B) / ((q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ)) := by
        rw [div_le_div_iff₀ hden_c hden_v]
        have hdiff_id :
            (A - (v : ℝ) * B) * ((q₀ : ℝ) + (c : ℝ) * (q₁ : ℝ)) -
              (A - (c : ℝ) * B) * ((q₀ : ℝ) + (v : ℝ) * (q₁ : ℝ)) =
            ((c : ℝ) - (v : ℝ)) * (A * (q₁ : ℝ) + B * (q₀ : ℝ)) := by ring
        have hnn : 0 ≤ ((c : ℝ) - (v : ℝ)) * (A * (q₁ : ℝ) + B * (q₀ : ℝ)) := by
          have : 0 ≤ (c : ℝ) - (v : ℝ) := by linarith
          positivity
        linarith
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans hstep2 hstep1))

/-- Helper translating a lower bound `u₀ ≤ |a log β - b log 2| / a` into an upper bound on `C.m`
via `exp_neg_le_quadratic`. -/
theorem cycle_min_lt_of_ratio_ge (C : NontrivialCycle) {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hu₀_lt : u₀ < 2)
    (hratio : u₀ ≤ |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)) :
    (C.m : ℝ) < 1 / (2 * beta * (u₀ * (1 - u₀ / 2))) := by
  have hbpos := beta_pos
  set u := |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)
  have h1 := cycle_min_lt_bound C
  have hrew : -|(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) = -u := by
    unfold u; ring
  rw [hrew] at h1
  have hexp_le : Real.exp (-u) ≤ Real.exp (-u₀) := Real.exp_le_exp.mpr (by linarith)
  have hquad : Real.exp (-u₀) ≤ 1 - u₀ + u₀ ^ 2 / 2 := exp_neg_le_quadratic hu₀.le
  have h1me_ge : u₀ * (1 - u₀ / 2) ≤ 1 - Real.exp (-u) := by nlinarith
  have hpos_lhs : 0 < 2 * beta * (u₀ * (1 - u₀ / 2)) := by
    have : 0 < 1 - u₀ / 2 := by linarith
    positivity
  have hmul_le : 2 * beta * (u₀ * (1 - u₀ / 2)) ≤ 2 * beta * (1 - Real.exp (-u)) := by
    nlinarith
  have hdiv_le :
      1 / (2 * beta * (1 - Real.exp (-u))) ≤ 1 / (2 * beta * (u₀ * (1 - u₀ / 2))) :=
    one_div_le_one_div_of_le hpos_lhs hmul_le
  linarith

/-! ## Section 6: All Five Exhaustive Cycle-Floor Bounds (Proposition 6(2) in Draft 8 & Proposition 7) -/

/-- **Cycle-floor bound for `L ≤ 20`:**
Every nontrivial cycle of length `L ≤ 20` has least element `m < 88.14` (hence `m ≤ 88`). -/
theorem cycle_min_lt_of_length_le_20 (C : NontrivialCycle) (hL : C.L ≤ 20) :
    (C.m : ℝ) < 8814 / 100 := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hL' : C.a + C.b < (1 + 1) + (1 + 1) * (7 + 6) := by rw [C.a_add_b]; omega
  have hΔ₀_neg : (1 : ℝ) * Real.log beta - (1 : ℝ) * Real.log 2 < -958 / 10000 := by linarith
  have hΔ₁_pos : 21888 / 1000000 < (7 : ℝ) * Real.log beta - (6 : ℝ) * Real.log 2 := by linarith
  have hΔ₁_up : (7 : ℝ) * Real.log beta - (6 : ℝ) * Real.log 2 < 21890 / 1000000 := by linarith
  have hsign :
      ((1 : ℝ) * Real.log beta - (1 : ℝ) * Real.log 2) *
        ((7 : ℝ) * Real.log beta - (6 : ℝ) * Real.log 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hA : |(1 : ℝ) * Real.log beta - (1 : ℝ) * Real.log 2| =
      -((1 : ℝ) * Real.log beta - (1 : ℝ) * Real.log 2) := abs_of_neg (by linarith)
  have hB : |(7 : ℝ) * Real.log beta - (6 : ℝ) * Real.log 2| =
      (7 : ℝ) * Real.log beta - (6 : ℝ) * Real.log 2 := abs_of_pos (by linarith)
  have hc : (1 : ℝ) * |(7 : ℝ) * Real.log beta - (6 : ℝ) * Real.log 2| <
      |(1 : ℝ) * Real.log beta - (1 : ℝ) * Real.log 2| := by rw [hA, hB]; linarith
  have hrat := unimodular_linear_form_lower_bound 1 1 7 6 1 (by omega) (by omega)
    (Or.inr (by norm_num)) (by simpa using hsign) (by simpa using hc) C.a C.b C.a_pos hL'
  simp only [Nat.cast_one, Nat.cast_ofNat] at hrat
  have hu₀ : (31268 / 10000000 : ℝ) ≤
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) := by
    refine le_trans ?_ hrat
    rw [hA, hB]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))
  have hm := cycle_min_lt_of_ratio_ge C (u₀ := 31268 / 10000000) (by norm_num) (by norm_num) hu₀
  have hden : (1 : ℝ) < (8814 / 100) * (2 * beta * ((31268 / 10000000) * (1 - (31268 / 10000000) / 2))) := by
    nlinarith [hbt.1]
  have hdiv : 1 / (2 * beta * ((31268 / 10000000 : ℝ) * (1 - (31268 / 10000000) / 2))) < 8814 / 100 := by
    have hpos : (0 : ℝ) < 2 * beta * ((31268 / 10000000) * (1 - (31268 / 10000000) / 2)) := by
      have := beta_pos; positivity
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

theorem cycle_min_le_88_of_length_le_20 (C : NontrivialCycle) (hL : C.L ≤ 20) : C.m ≤ 88 := by
  have h := cycle_min_lt_of_length_le_20 C hL
  have h89 : (C.m : ℝ) < (89 : ℕ) := by push_cast; linarith
  have hnat : C.m < 89 := by exact_mod_cast h89
  omega

/-- **Cycle-floor bound for `L ≤ 400`:**
Every nontrivial cycle of length `L ≤ 400` has least element `m < 20952.14` (hence `m ≤ 20952`). -/
theorem cycle_min_lt_of_length_le_400 (C : NontrivialCycle) (hL : C.L ≤ 400) :
    (C.m : ℝ) < 2095214 / 100 := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hL' : C.a + C.b < (94 + 81) + (0 + 1) * (159 + 137) := by rw [C.a_add_b]; omega
  have hΔ₀_neg : (94 : ℝ) * Real.log beta - (81 : ℝ) * Real.log 2 < -3124 / 1000000 := by linarith
  have hΔ₁_pos : 2088132374407529 / 10 ^ 18 < (159 : ℝ) * Real.log beta - (137 : ℝ) * Real.log 2 := by
    linarith
  have hsign :
      ((94 : ℝ) * Real.log beta - (81 : ℝ) * Real.log 2) *
        ((159 : ℝ) * Real.log beta - (137 : ℝ) * Real.log 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hA : |(94 : ℝ) * Real.log beta - (81 : ℝ) * Real.log 2| =
      -((94 : ℝ) * Real.log beta - (81 : ℝ) * Real.log 2) := abs_of_neg (by linarith)
  have hB : |(159 : ℝ) * Real.log beta - (137 : ℝ) * Real.log 2| =
      (159 : ℝ) * Real.log beta - (137 : ℝ) * Real.log 2 := abs_of_pos (by linarith)
  have hc : (0 : ℝ) * |(159 : ℝ) * Real.log beta - (137 : ℝ) * Real.log 2| <
      |(94 : ℝ) * Real.log beta - (81 : ℝ) * Real.log 2| := by rw [hA]; linarith
  have hrat := unimodular_linear_form_lower_bound 94 81 159 137 0 (by omega) (by omega)
    (Or.inr (by norm_num)) (by simpa using hsign) (by simpa using hc) C.a C.b C.a_pos hL'
  simp only [Nat.cast_zero, Nat.cast_ofNat] at hrat
  have hu₀ : (1313290801514169 / 10 ^ 20 : ℝ) ≤
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) := by
    refine le_trans ?_ hrat
    rw [hA, hB]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))
  have hm := cycle_min_lt_of_ratio_ge C (u₀ := 1313290801514169 / 10 ^ 20)
    (by norm_num) (by norm_num) hu₀
  have hpos : (0 : ℝ) < 2 * beta * ((1313290801514169 / 10 ^ 20) *
      (1 - (1313290801514169 / 10 ^ 20) / 2)) := by
    have := beta_pos; positivity
  have hdiv : 1 / (2 * beta * ((1313290801514169 / 10 ^ 20 : ℝ) *
      (1 - (1313290801514169 / 10 ^ 20) / 2))) < 2095214 / 100 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [hbt.1]
  linarith

/-- **Cycle-floor bound for `L ≤ 3,000`:**
Every nontrivial cycle of length `L ≤ 3,000` has least element `m < 12,574,884.79`
(hence `m ≤ 12,574,884`). -/
theorem cycle_min_lt_of_length_le_3000 (C : NontrivialCycle) (hL : C.L ≤ 3000) :
    (C.m : ℝ) < 1257488479 / 100 := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hL' : C.a + C.b < (253 + 218) + (2 + 1) * (665 + 573) := by rw [C.a_add_b]; omega
  have hΔ₀_neg : (253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2 < -103679 / 100000000 := by linarith
  have hΔ₁_pos : 145513701962 / 10 ^ 16 < (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 := by
    linarith
  have hΔ₁_up : (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 < 145513702 / 10 ^ 13 := by
    linarith
  have hsign :
      ((253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2) *
        ((665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hA : |(253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2| =
      -((253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2) := abs_of_neg (by linarith)
  have hB : |(665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2| =
      (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 := abs_of_pos (by linarith)
  have hc : (2 : ℝ) * |(665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2| <
      |(253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2| := by rw [hA, hB]; linarith
  have hrat := unimodular_linear_form_lower_bound 253 218 665 573 2 (by omega) (by omega)
    (Or.inr (by norm_num)) (by simpa using hsign) (by simpa using hc) C.a C.b C.a_pos hL'
  simp only [Nat.cast_ofNat] at hrat
  have hu₀ : (2188175969278 / 10 ^ 20 : ℝ) ≤
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) := by
    refine le_trans ?_ hrat
    rw [hA, hB]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))
  have hm := cycle_min_lt_of_ratio_ge C (u₀ := 2188175969278 / 10 ^ 20)
    (by norm_num) (by norm_num) hu₀
  have hpos : (0 : ℝ) < 2 * beta * ((2188175969278 / 10 ^ 20) *
      (1 - (2188175969278 / 10 ^ 20) / 2)) := by
    have := beta_pos; positivity
  have hdiv :
      1 / (2 * beta * ((2188175969278 / 10 ^ 20 : ℝ) *
        (1 - (2188175969278 / 10 ^ 20) / 2))) < 1257488479 / 100 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [hbt.1]
  linarith

/-- **Cycle-floor bound for `S = 2,000,000,001` (`L ≥ 88,369`):**
Any nontrivial cycle with length `L < 88,369` has `m < 708,000,000` (in particular
`m ≤ 2,000,000,001`). -/
theorem cycle_min_lt_of_length_lt_88369 (C : NontrivialCycle) (hL : C.L < 88369) :
    (C.m : ℝ) < 708000000 := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hL' : C.a + C.b < (253 + 218) + (70 + 1) * (665 + 573) := by rw [C.a_add_b]; omega
  have hΔ₀_neg : (253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2 < -10367905 / 10000000000 := by
    linarith
  have hΔ₁_pos : 145513701 / 10000000000000 < (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 := by
    linarith
  have hΔ₁_up : (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 < 145513703 / 10000000000000 := by
    linarith
  have hsign :
      ((253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2) *
        ((665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hA : |(253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2| =
      -((253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2) := abs_of_neg (by linarith)
  have hB : |(665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2| =
      (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 := abs_of_pos (by linarith)
  have hc : (70 : ℝ) * |(665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2| <
      |(253 : ℝ) * Real.log beta - (218 : ℝ) * Real.log 2| := by rw [hA, hB]; linarith
  have hrat := unimodular_linear_form_lower_bound 253 218 665 573 70 (by omega) (by omega)
    (Or.inr (by norm_num)) (by simpa using hsign) (by simpa using hc) C.a C.b C.a_pos hL'
  simp only [Nat.cast_ofNat] at hrat
  have hu₀ : (3887 / 10000000000000 : ℝ) ≤
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) := by
    refine le_trans ?_ hrat
    rw [hA, hB]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))
  have hm := cycle_min_lt_of_ratio_ge C (u₀ := 3887 / 10000000000000)
    (by norm_num) (by norm_num) hu₀
  have hpos : (0 : ℝ) < 2 * beta * ((3887 / 10000000000000) *
      (1 - (3887 / 10000000000000) / 2)) := by
    have := beta_pos; positivity
  have hdiv :
      1 / (2 * beta * ((3887 / 10000000000000 : ℝ) *
        (1 - (3887 / 10000000000000) / 2))) < 708000000 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [hbt.1]
  linarith

theorem cycle_length_ge_88369_of_min_gt (C : NontrivialCycle) (hm : 2000000001 < C.m) :
    88369 ≤ C.L := by
  by_contra hlt
  push Not at hlt
  have h := cycle_min_lt_of_length_lt_88369 C hlt
  have hm' : (2000000001 : ℝ) < (C.m : ℝ) := by exact_mod_cast hm
  linarith

/-- **Cycle-floor bound for `S = 3,621,000,001` (`L ≥ 266,345` — Proposition 6(2) in Draft 8 & Proposition 7):**
Any nontrivial cycle of length `L < 266,345` satisfies `m < 3,620,904,122` (in particular
`m < 3,621,000,001`). -/
theorem cycle_min_lt_of_length_lt_266345 (C : NontrivialCycle) (hL : C.L < 266345) :
    (C.m : ℝ) < 3620904122 := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hL' : C.a + C.b < (665 + 573) + (2 + 1) * (47468 + 40901) := by rw [C.a_add_b]; omega
  have hΔ₀_pos : 14551370196216 / 10 ^ 18 < (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 := by
    linarith
  have hΔ₁_neg : (47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2 < -364321817425 / 10 ^ 17 := by
    linarith
  have hΔ₁_low : -364321817433 / 10 ^ 17 < (47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2 := by
    linarith
  have hsign :
      ((665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2) *
        ((47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hA : |(665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2| =
      (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2 := abs_of_pos (by linarith)
  have hB : |(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| =
      -((47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2) := abs_of_neg (by linarith)
  have hc : (2 : ℝ) * |(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| <
      |(665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2| := by rw [hA, hB]; linarith
  have hrat := unimodular_linear_form_lower_bound 665 573 47468 40901 2 (by omega) (by omega)
    (Or.inl (by norm_num)) (by simpa using hsign) (by simpa using hc) C.a C.b C.a_pos hL'
  simp only [Nat.cast_ofNat] at hrat
  have hu₀ : (759922369804 / 10 ^ 22 : ℝ) ≤
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ) := by
    refine le_trans ?_ hrat
    rw [hA, hB]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))
  have hm := cycle_min_lt_of_ratio_ge C (u₀ := 759922369804 / 10 ^ 22)
    (by norm_num) (by norm_num) hu₀
  have hpos : (0 : ℝ) < 2 * beta * ((759922369804 / 10 ^ 22) *
      (1 - (759922369804 / 10 ^ 22) / 2)) := by
    have := beta_pos; positivity
  have hdiv :
      1 / (2 * beta * ((759922369804 / 10 ^ 22 : ℝ) *
        (1 - (759922369804 / 10 ^ 22) / 2))) < 3620904122 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [hbt.1]
  linarith

theorem cycle_length_ge_266345_of_min_gt (C : NontrivialCycle) (hm : 3621000001 < C.m) :
    266345 ≤ C.L := by
  by_contra hlt
  push Not at hlt
  have h := cycle_min_lt_of_length_lt_266345 C hlt
  have hm' : (3621000001 : ℝ) < (C.m : ℝ) := by exact_mod_cast hm
  linarith

/-- **Proposition 7 (Complete Deduction from Atomic Stopping-Time Sweep Hypothesis):**
Given ONLY the atomic external hypothesis that every odd integer `3 ≤ n ≤ 3,621,000,001`
drops below itself in finitely many steps, every `1 ≤ n ≤ 3,621,000,001` reaches `1` AND every
nontrivial cycle of `T` has length at least `266,345`. -/
theorem cycle_length_ge_266345_of_sweep
    (hsweep : ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ 3621000001 → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3621000001 → ReachesOne n) ∧
      ∀ C : NontrivialCycle, 266345 ≤ C.L := by
  have hreach := reaches_one_of_odd_stopping_sweep 3621000001 hsweep
  refine ⟨hreach, fun C => ?_⟩
  exact cycle_length_ge_266345_of_min_gt C (C.sweep_lt_m 3621000001 hreach)

/-- **Negative-Mutation Control #5 (Section 4.3):**
The Theorem 4 bound for the `88,369`-step pair `(a, b) = (47468, 40901)` lies strictly between
`2,000,000,001` and `3,621,000,001`, so lowering the sweep threshold to `2,000,000,001` re-admits
the `88,369`-step pair. -/
theorem mutation_control_88369_bracket :
    (2000000001 : ℝ) <
      1 / (2 * beta *
        (1 - Real.exp (-|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468))) ∧
    1 / (2 * beta *
        (1 - Real.exp (-|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468))) <
      3621000001 := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hΔ_neg : (47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2 < -364321813 / 100000000000000 := by
    linarith
  have hΔ_low : -364321822 / 100000000000000 < (47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2 := by
    linarith
  set u := |(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468
  have habs : |(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| =
      -((47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2) := abs_of_neg (by linarith)
  have hu_lo : (364321813 / (47468 * 100000000000000) : ℝ) < u := by
    unfold u; rw [habs]; linarith
  have hu_hi : u < (364321822 / (47468 * 100000000000000) : ℝ) := by
    unfold u; rw [habs]; linarith
  have hu_pos : 0 < u := lt_trans (by norm_num) hu_lo
  have h1me_pos : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
    linarith
  have hrew : -|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468 = -u := by
    unfold u; ring
  rw [hrew]
  constructor
  · -- Lower bound: 1 - exp (-u) ≤ u (from 1 - u ≤ exp (-u))
    have h1me_le : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hden_pos : 0 < 2 * beta * (1 - Real.exp (-u)) := by have := beta_pos; positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith [hbt.2, h1me_le, hu_hi]
  · -- Upper bound: 1 - exp (-u) ≥ u - u^2 / 2
    have hquad := exp_neg_le_quadratic hu_pos.le
    have h1me_ge : u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by linarith
    have hden_pos : 0 < 2 * beta * (1 - Real.exp (-u)) := by have := beta_pos; positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith [hbt.1, h1me_ge, hu_lo, hu_hi]

/-- **Conjecture 8 Equivalence:** `CubeRoot6Conjecture` holds if and only if `T` has no nontrivial
cycle and every positive integer has a bounded orbit under `T`. -/
theorem cubeRoot6Conjecture_iff_no_nontrivial_cycle_and_bounded :
    CubeRoot6Conjecture ↔
      (IsEmpty NontrivialCycle ∧ ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B) := by
  constructor
  · intro hconj
    refine ⟨⟨fun C => C.not_reachesOne (hconj C.m C.m_pos)⟩, fun n hn => ?_⟩
    obtain ⟨k₀, hk₀⟩ := hconj n hn
    let B := max 2 ((Finset.range k₀).sup (fun i => T^[i] n))
    refine ⟨B, fun k => ?_⟩
    by_cases hk : k < k₀
    · have hle : T^[k] n ≤ (Finset.range k₀).sup (fun i => T^[i] n) :=
        Finset.le_sup (f := fun i => T^[i] n) (Finset.mem_range.mpr hk)
      exact le_trans hle (le_max_right _ _)
    · push Not at hk
      have hrew : T^[k] n = T^[k - k₀] 1 := by
        have hadd : (k - k₀) + k₀ = k := Nat.sub_add_cancel hk
        conv_lhs => rw [← hadd]
        rw [Function.iterate_add_apply, hk₀]
      rw [hrew]
      have hle2 : T^[k - k₀] 1 ≤ 2 := by
        rcases Nat.even_or_odd (k - k₀) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [show k - k₀ = 2 * r by omega, T_iterate_one_even]; omega
        · rw [hr, T_iterate_one_odd]
      exact le_trans hle2 (le_max_left _ _)
  · rintro ⟨hno, hbdd⟩ n hn
    obtain ⟨B, hB⟩ := hbdd n hn
    -- Pigeonhole on k ∈ range (B + 2) into range (B + 1)
    have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by
      simp
    have hmaps : Set.MapsTo (fun k => T^[k] n) (Finset.range (B + 2) : Set ℕ)
        (Finset.range (B + 1) : Set ℕ) := by
      intro k _
      simp only [Finset.mem_coe, Finset.mem_range]
      have := hB k
      omega
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    -- Order i < j without loss of generality
    obtain ⟨p, q, hpq, hpq_eq⟩ : ∃ p q : ℕ, p < q ∧ T^[p] n = T^[q] n := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, hlt, heq⟩
      · exact ⟨j, i, hgt, heq.symm⟩
    set L := q - p
    have hLpos : 1 ≤ L := by omega
    set x₀ := T^[p] n
    have hper_x0 : T^[L] x₀ = x₀ := by
      unfold x₀
      rw [← Function.iterate_add_apply, show L + p = q by omega]
      exact hpq_eq.symm
    have hmod_x0 : ∀ t : ℕ, T^[t] x₀ = T^[t % L] x₀ := by
      have hmul : ∀ c : ℕ, T^[L * c] x₀ = x₀ := by
        intro c
        induction c with
        | zero => simp
        | succ c ih =>
          rw [show L * (c + 1) = L + L * c by ring, Function.iterate_add_apply, ih, hper_x0]
      intro t
      calc
        T^[t] x₀ = T^[t % L + L * (t / L)] x₀ := by
          congr 1; exact (Nat.mod_add_div t L).symm
        _ = T^[t % L] (T^[L * (t / L)] x₀) := Function.iterate_add_apply T _ _ _
        _ = T^[t % L] x₀ := by rw [hmul]
    let S := (Finset.range L).image (fun r => T^[r] x₀)
    have hS_ne : S.Nonempty := ⟨T^[0] x₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hLpos, rfl⟩⟩
    set m := S.min' hS_ne
    have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.mem_image.mp hm_mem
    have hm_pos : 1 ≤ m := by
      rw [← hr₀_eq]
      unfold x₀
      rw [← Function.iterate_add_apply]
      exact T_iterate_pos hn (r₀ + p)
    have hm_per : T^[L] m = m := by
      rw [← hr₀_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper_x0]
    have hm_min : ∀ t : ℕ, t < L → m ≤ T^[t] m := by
      intro t _
      have hmem : T^[t] m ∈ S := by
        rw [← hr₀_eq, ← Function.iterate_add_apply, hmod_x0]
        exact Finset.mem_image.mpr ⟨(t + r₀) % L, Finset.mem_range.mpr (Nat.mod_lt _ hLpos), rfl⟩
      exact Finset.min'_le S _ hmem
    have hm12 : m = 1 ∨ m = 2 := by
      by_contra hnt
      push Not at hnt
      exact hno.false ⟨m, L, hm_pos, hLpos, hm_per, hm_min, hnt⟩
    rcases hm12 with hm1 | hm2
    · refine ⟨r₀ + p, ?_⟩
      rw [Function.iterate_add_apply]
      change T^[r₀] x₀ = 1
      rw [hr₀_eq, hm1]
    · refine ⟨1 + (r₀ + p), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      change T^[1] (T^[r₀] x₀) = 1
      rw [hr₀_eq, hm2, Function.iterate_one, T_two]

end CubeRoot6Map
