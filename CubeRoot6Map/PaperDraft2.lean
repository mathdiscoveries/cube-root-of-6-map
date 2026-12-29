/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubeRoot6Map.Defs
public import CubeRoot6Map.Hidden3n
public import CubeRoot6Map.CycleBound
public import CubeRoot6Map.WeylTorus
public import CubeRoot6Map.OddRunDensity
public import CubeRoot6Map.Examples

public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Draft 2 Headline Alignment Bundles for `CubeRoot6Map`

Pure-kernel, 100% additive 1-to-1 alignment theorems for `papers/cube-root-of-6-map/draft2/`:
- `paper_prop1_cube_criterion` (Proposition 1, `prop:cube-criterion`, unconditional pure-kernel)
- `paper_thm2_hidden_3n` (Theorem 2, `thm:hidden-3n`, unconditional pure-kernel)
- `paper_prop3_easy_descents` (Proposition 3, `prop:easy-descents`, unconditional pure-kernel)
- `paper_thm4_cycle_bound` (Theorem 4, `thm:cycle-bound`, unconditional pure-kernel)
- `paper_thm5_odd_run_density` (Theorem 5, `thm:odd-run-density`, unconditional pure-kernel)
- `paper_prop6_kernel_checks` (Proposition 6, `prop:kernel-checks`, unconditional pure-kernel)
- `paper_prop7_committed_sweep` (Proposition 7, `prop:committed-sweep`, pure-kernel deduction
  from the atomic external odd stopping-time sweep predicate through `3,621,000,001`)

All seven upstream files (`CubeRoot6Map.lean` and `CubeRoot6Map/{Defs,Hidden3n,CycleBound,
WeylTorus,OddRunDensity,Examples}.lean`) remain untouched. Note that docstrings in upstream
`Defs.lean` and `CycleBound.lean` refer to Draft 1 numbering ("Conjecture 8"), which corresponds
to Draft 2 Conjecture 9 (`CubeRoot6Conjecture`).
-/

@[expose] public section

namespace CubeRoot6Map

open Filter MeasureTheory Topology

/-! ## Section 1: Exact Floor-Formula, Uniqueness, Minimality, and Sharpness Bridges -/

/-- The pure-kernel integer cube root `icbrt x` agrees literally with `Nat.floor (x^(1/3))`. -/
theorem icbrt_eq_natFloor_rpow (x : ℕ) :
    icbrt x = Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hrpow0 : (0 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0 _
  have hcube : ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (x : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hle : ((icbrt x : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
    by_contra hlt
    push Not at hlt
    have hpow : ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < ((icbrt x : ℕ) : ℝ) ^ 3 := by gcongr
    rw [hcube] at hpow
    have hnat : ((icbrt x : ℕ) : ℝ) ^ 3 ≤ (x : ℝ) := by
      exact_mod_cast icbrt_le x
    linarith
  have hlt : (x : ℝ) ^ ((1 : ℝ) / 3) < ((icbrt x : ℕ) : ℝ) + 1 := by
    by_contra hge
    push Not at hge
    have hpow : (((icbrt x : ℕ) : ℝ) + 1) ^ 3 ≤ ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by gcongr
    rw [hcube] at hpow
    have hnat : (x : ℝ) < (((icbrt x : ℕ) : ℝ) + 1) ^ 3 := by
      exact_mod_cast lt_succ_icbrt x
    linarith
  symm
  exact (Nat.floor_eq_iff hrpow0).mpr ⟨hle, hlt⟩

/-- Literal real-radical floor formula of Proposition 1:
`T n = ⌊(⌊(48 n^3)^(1/3)⌋ + 1) / 2⌋` for every odd `n`. -/
theorem T_odd_eq_natFloor_formula {n : ℕ} (hodd : Odd n) :
    T n = (Nat.floor (((48 * n ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) + 1) / 2 := by
  rw [T_odd hodd, oddStep, icbrt_eq_natFloor_rpow]

/-- Strict uniqueness of the nearest integer `T n` to `n * 6^(1/3)` for every odd `n ≥ 1`. -/
theorem T_odd_unique_nearest_int {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n)
    (k : ℤ) (hk : k ≠ (T n : ℤ)) :
    |((T n : ℕ) : ℝ) - (n : ℝ) * beta| < |(k : ℝ) - (n : ℝ) * beta| := by
  have hlt : |((T n : ℕ) : ℝ) - (n : ℝ) * beta| < 1 / 2 :=
    (T_odd_eq_iff_real hodd hn).mp rfl
  have hdiff_int : (1 : ℤ) ≤ |k - (T n : ℤ)| := by
    have hne : k - (T n : ℤ) ≠ 0 := sub_ne_zero.mpr hk
    exact Int.one_le_abs hne
  have hdiff_real : (1 : ℝ) ≤ |(k : ℝ) - ((T n : ℕ) : ℝ)| := by
    exact_mod_cast hdiff_int
  have htri : |(k : ℝ) - ((T n : ℕ) : ℝ)| ≤
      |(k : ℝ) - (n : ℝ) * beta| + |((T n : ℕ) : ℝ) - (n : ℝ) * beta| := by
    calc
      |(k : ℝ) - ((T n : ℕ) : ℝ)|
          = |((k : ℝ) - (n : ℝ) * beta) - (((T n : ℕ) : ℝ) - (n : ℝ) * beta)| := by ring_nf
      _ ≤ |(k : ℝ) - (n : ℝ) * beta| + |((T n : ℕ) : ℝ) - (n : ℝ) * beta| := abs_sub _ _
  linarith

/-- Orbit-form closure of the `3n` channel: no positive integer executes `d = 0` tripling blocks
at every `4r`-th iterate for all `r : ℕ`. -/
theorem no_infinite_3n_channel_orbit {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ r : ℕ, IsTriplingBlock (T^[4 * r] n) := by
  intro hall
  exact no_infinite_3n_channel hn (fun j => executesTriplingPasses_of_orbit (fun r _ => hall r))

/-! ### Pure-Kernel Minimality of `15` (`d = -1`) and `51` (`d = +1`) -/

private def cubeOk2 (n m : ℕ) : Bool :=
  decide (n % 2 = 1 ∧ 1 ≤ n ∧ 1 ≤ m ∧ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3)

private theorem T_eq_of_cubeOk2 {n m : ℕ} (h : cubeOk2 n m = true) : T n = m := by
  unfold cubeOk2 at h
  have h' := of_decide_eq_true h
  exact T_odd_eq_of_cube h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2

private def checkNotOffset (d0 : ℤ) (n m1 m2 m3 : ℕ) : Bool :=
  cubeOk2 n m1 &&
    if m1 % 2 == 0 then true
    else cubeOk2 m1 m2 &&
      if m2 % 2 == 0 then true
      else cubeOk2 m2 m3 && decide ((m3 : ℤ) ≠ 6 * (n : ℤ) + d0)

private theorem not_three_odd_offset_of_check {d0 : ℤ} {n m1 m2 m3 : ℕ}
    (h : checkNotOffset d0 n m1 m2 m3 = true) :
    ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) + d0) := by
  unfold checkNotOffset at h
  simp only [Bool.and_eq_true] at h
  have ht1 : T n = m1 := T_eq_of_cubeOk2 h.1
  rintro ⟨hodd1, hodd2, heq3⟩
  by_cases hm1 : m1 % 2 = 0
  · have h1 := Nat.odd_iff.mp hodd1
    rw [ht1] at h1
    omega
  · have hm1_beq : (m1 % 2 == 0) = false := beq_false_of_ne hm1
    have hrest := h.2
    rw [hm1_beq] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
    have ht2 : T^[2] n = m2 := by
      change T (T n) = m2; rw [ht1]; exact T_eq_of_cubeOk2 hrest.1
    by_cases hm2 : m2 % 2 = 0
    · have h2 := Nat.odd_iff.mp hodd2
      rw [ht2] at h2
      omega
    · have hm2_beq : (m2 % 2 == 0) = false := beq_false_of_ne hm2
      have hrest2 := hrest.2
      rw [hm2_beq] at hrest2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest2
      have ht3 : T^[3] n = m3 := by
        change T (T^[2] n) = m3; rw [ht2]; exact T_eq_of_cubeOk2 hrest2.1
      have hne : (m3 : ℤ) ≠ 6 * (n : ℤ) + d0 := of_decide_eq_true hrest2.2
      rw [ht3] at heq3
      exact hne heq3

private def witnessesBelow51 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 0, 0), (3, 5, 9, 16), (5, 9, 16, 0), (7, 13, 24, 0), (9, 16, 0, 0),
   (11, 20, 0, 0), (13, 24, 0, 0), (15, 27, 49, 89), (17, 31, 56, 0), (19, 35, 64, 0),
   (21, 38, 0, 0), (23, 42, 0, 0), (25, 45, 82, 0), (27, 49, 89, 162), (29, 53, 96, 0),
   (31, 56, 0, 0), (33, 60, 0, 0), (35, 64, 0, 0), (37, 67, 122, 0), (39, 71, 129, 234),
   (41, 75, 136, 0), (43, 78, 0, 0), (45, 82, 0, 0), (47, 85, 154, 0), (49, 89, 162, 0)]

private theorem witnessesBelow15_neg1_ok :
    (witnessesBelow51.take 7).all (fun t => checkNotOffset (-1) t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private theorem witnessesBelow51_pos1_ok :
    witnessesBelow51.all (fun t => checkNotOffset 1 t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

/-- Pure-kernel minimality of `15` as the smallest odd start with a `d = -1` three-odd-step block. -/
theorem smallest_neg_one_block_15 :
    (Odd 15 ∧ Odd (T 15) ∧ Odd (T^[2] 15) ∧ (T^[3] 15 : ℤ) = 6 * 15 - 1) ∧
    ∀ n : ℕ, Odd n → n < 15 → ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) - 1) := by
  have h15 := orbit_start_15_prefix
  refine ⟨⟨⟨7, rfl⟩, ?_, ?_, by omega⟩, fun n hodd hlt => ?_⟩
  · have ht1 : T 15 = 27 := T_15
    rw [ht1]; exact ⟨13, rfl⟩
  · have ht2 : T^[2] 15 = 49 := by change T (T 15) = 49; rw [T_15, T_27]
    rw [ht2]; exact ⟨24, rfl⟩
  · rcases hodd with ⟨k, rfl⟩
    have hk : k < 7 := by omega
    have hcov : ∀ k < 7, (witnessesBelow51.take 7).any (fun t => t.1 == 2 * k + 1) = true := by
      decide
    obtain ⟨⟨a, b, c, d⟩, hmem, heq⟩ := List.any_eq_true.mp (hcov k hk)
    have ha : a = 2 * k + 1 := eq_of_beq heq
    subst ha
    have hchk := List.all_eq_true.mp witnessesBelow15_neg1_ok _ hmem
    simpa only [sub_eq_add_neg] using not_three_odd_offset_of_check hchk

/-- Pure-kernel minimality of `51` as the smallest odd start with a `d = +1` three-odd-step block. -/
theorem smallest_pos_one_block_51 :
    (Odd 51 ∧ Odd (T 51) ∧ Odd (T^[2] 51) ∧ (T^[3] 51 : ℤ) = 6 * 51 + 1) ∧
    ∀ n : ℕ, Odd n → n < 51 → ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) + 1) := by
  have h51 := orbit_start_51_pos_one
  refine ⟨⟨⟨25, rfl⟩, ?_, ?_, by omega⟩, fun n hodd hlt => ?_⟩
  · have ht1 : T 51 = 93 := T_51
    rw [ht1]; exact ⟨46, rfl⟩
  · have ht2 : T^[2] 51 = 169 := by change T (T 51) = 169; rw [T_51, T_93]
    rw [ht2]; exact ⟨84, rfl⟩
  · rcases hodd with ⟨k, rfl⟩
    have hk : k < 25 := by omega
    have hcov : ∀ k < 25, witnessesBelow51.any (fun t => t.1 == 2 * k + 1) = true := by
      decide
    obtain ⟨⟨a, b, c, d⟩, hmem, heq⟩ := List.any_eq_true.mp (hcov k hk)
    have ha : a = 2 * k + 1 := eq_of_beq heq
    subst ha
    have hchk := List.all_eq_true.mp witnessesBelow51_pos1_ok _ hmem
    exact not_three_odd_offset_of_check hchk

/-- Pure-kernel sharpness witness for the critical surviving step-count pair
`(a, b) = (143,069, 123,276)` (`L = 266,345`): its Theorem 4 upper bound lies in
`(10,869,697,130, 10,869,697,132)`, strictly above the sweep threshold `3,621,000,001`. -/
theorem cycle_floor_266345_critical_pair :
    143069 + 123276 = 266345 ∧
    (10869697130 : ℝ) <
      1 / (2 * beta *
        (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069))) ∧
    1 / (2 * beta *
        (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069))) <
      10869697132 := by
  refine ⟨by norm_num, ?_⟩
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
  have hΔ_pos : (36217156732 / 10 ^ 16 : ℝ) <
      (143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2 := by linarith
  have hΔ_hi : (143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2 <
      36217156735 / 10 ^ 16 := by linarith
  set u := |(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069
  have habs : |(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| =
      (143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2 := abs_of_pos (by linarith)
  have hu_lo : (36217156732 / (143069 * 10 ^ 16) : ℝ) < u := by
    unfold u; rw [habs]; linarith
  have hu_hi : u < (36217156735 / (143069 * 10 ^ 16) : ℝ) := by
    unfold u; rw [habs]; linarith
  have hu_pos : 0 < u := lt_trans (by norm_num) hu_lo
  have h1me_pos : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
    linarith
  have hrew : -|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069 = -u := by
    unfold u; ring
  rw [hrew]
  constructor
  · have h1me_le : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hden_pos : 0 < 2 * beta * (1 - Real.exp (-u)) := by have := beta_pos; positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith [hbt.2, h1me_le, hu_hi]
  · have hquad := exp_neg_le_quadratic hu_pos.le
    have h1me_ge : u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by linarith
    have hden_pos : 0 < 2 * beta * (1 - Real.exp (-u)) := by have := beta_pos; positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith [hbt.1, h1me_ge, hu_lo, hu_hi]

/-- Pure-kernel proof that `11` has exact least period `24` under the floor sibling `T_floor`. -/
theorem floor_cycle_11_least_period_24 :
    T_floor^[24] 11 = 11 ∧ ∀ k : ℕ, 1 ≤ k → k < 24 → T_floor^[k] 11 ≠ 11 := by
  have h1 : T_floor 11 = 19 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h2 : T_floor 19 = 34 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h3 : T_floor 34 = 17 := T_floor_two_mul 17
  have h4 : T_floor 17 = 30 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h5 : T_floor 30 = 15 := T_floor_two_mul 15
  have h6 : T_floor 15 = 27 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h7 : T_floor 27 = 49 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h8 : T_floor 49 = 89 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h9 : T_floor 89 = 161 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h10 : T_floor 161 = 292 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h11 : T_floor 292 = 146 := T_floor_two_mul 146
  have h12 : T_floor 146 = 73 := T_floor_two_mul 73
  have h13 : T_floor 73 = 132 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h14 : T_floor 132 = 66 := T_floor_two_mul 66
  have h15 : T_floor 66 = 33 := T_floor_two_mul 33
  have h16 : T_floor 33 = 59 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h17 : T_floor 59 = 107 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h18 : T_floor 107 = 194 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h19 : T_floor 194 = 97 := T_floor_two_mul 97
  have h20 : T_floor 97 = 176 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  have h21 : T_floor 176 = 88 := T_floor_two_mul 88
  have h22 : T_floor 88 = 44 := T_floor_two_mul 44
  have h23 : T_floor 44 = 22 := T_floor_two_mul 22
  have h24 : T_floor 22 = 11 := T_floor_two_mul 11
  refine ⟨mutation_control_1_floor_cycles.2, fun k hk1 hk24 => ?_⟩
  interval_cases k <;>
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24] <;>
    omega

private theorem bound_le_of_ratio_ge {a b : ℕ} {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hu₀_lt : u₀ < 2)
    (hratio : u₀ ≤ |(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)) :
    1 / (2 * beta *
      (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) ≤
      1 / (2 * beta * (u₀ * (1 - u₀ / 2))) := by
  set u := |(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)
  have hrew : -|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ) = -u := by
    unfold u; ring
  rw [hrew]
  have h1 : Real.exp (-u) ≤ Real.exp (-u₀) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-u₀) ≤ 1 - u₀ + u₀ ^ 2 / 2 := exp_neg_le_quadratic hu₀.le
  have h3 : u₀ * (1 - u₀ / 2) ≤ 1 - Real.exp (-u) := by nlinarith
  have h1m : 0 < 1 - u₀ / 2 := by linarith
  have hpos_lo : 0 < 2 * beta * (u₀ * (1 - u₀ / 2)) := by have := beta_pos; positivity
  have hden_le : 2 * beta * (u₀ * (1 - u₀ / 2)) ≤ 2 * beta * (1 - Real.exp (-u)) := by
    have := beta_pos; nlinarith
  exact one_div_le_one_div_of_le hpos_lo hden_le

/-- Pure-kernel free-pair exclusion and uniqueness at `L = 266,345`:
for every pair of natural numbers `(a, b)` with `a ≥ 1`, if `a + b < 266,345` or
`a + b = 266,345 ∧ (a, b) ≠ (143,069, 123,276)`, then the Theorem 4 upper bound `B(a, b)` is
strictly below `3,620,904,122` (hence strictly below `3,621,000,001`). Combined with
`cycle_floor_266345_critical_pair`, `(143,069, 123,276)` is the unique shortest surviving
count pair under `B(a, b) > 3,621,000,001`, unconditionally of whether any nontrivial cycle exists. -/
theorem cycle_bound_free_pair_floor_266345 :
    (∀ a b : ℕ, 1 ≤ a → a + b < 266345 →
      1 / (2 * beta *
        (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
        3620904122) ∧
    (∀ a b : ℕ, 1 ≤ a → a + b = 266345 → (a, b) ≠ (143069, 123276) →
      1 / (2 * beta *
        (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
        3620904122) := by
  have h2 := log_two_bounds
  have hb := log_beta_bounds
  have hbt := beta_tight_bounds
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
  have hpos : (0 : ℝ) < 2 * beta * ((759922369804 / 10 ^ 22) *
      (1 - (759922369804 / 10 ^ 22) / 2)) := by
    have := beta_pos; positivity
  have hdiv :
      1 / (2 * beta * ((759922369804 / 10 ^ 22 : ℝ) *
        (1 - (759922369804 / 10 ^ 22) / 2))) < 3620904122 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [hbt.1]
  constructor
  · intro a b ha hL
    have hL' : a + b < (665 + 573) + (2 + 1) * (47468 + 40901) := by omega
    have hrat := unimodular_linear_form_lower_bound 665 573 47468 40901 2 (by omega) (by omega)
      (Or.inl (by norm_num)) (by simpa using hsign) (by simpa using hc) a b ha hL'
    simp only [Nat.cast_ofNat] at hrat
    have hu₀ : (759922369804 / 10 ^ 22 : ℝ) ≤
        |(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ) := by
      refine le_trans ?_ hrat
      rw [hA, hB]
      refine le_min (by linarith) (le_min (by linarith) (by linarith))
    exact lt_of_le_of_lt (bound_le_of_ratio_ge (by norm_num) (by norm_num) hu₀) hdiv
  · intro a b ha hL hne
    set u : ℤ := (a : ℤ) * 40901 - (b : ℤ) * 47468
    set v : ℤ := -(a : ℤ) * 573 + (b : ℤ) * 665
    have huv_a : (a : ℤ) = u * 665 + v * 47468 := by omega
    have huv_b : (b : ℤ) = u * 573 + v * 40901 := by omega
    have hsum : 1238 * u + 88369 * v = 266345 := by omega
    have hnot13 : ¬ (u = 1 ∧ v = 3) := by
      rintro ⟨hu1, hv3⟩
      apply hne
      exact Prod.ext (by omega) (by omega)
    have hcases : (u ≤ 0 ∧ 1 ≤ v) ∨ (1 ≤ u ∧ v ≤ 0) := by omega
    have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have ha_real : (a : ℝ) = (u : ℝ) * 665 + (v : ℝ) * 47468 := by exact_mod_cast huv_a
    have hb_real : (b : ℝ) = (u : ℝ) * 573 + (v : ℝ) * 40901 := by exact_mod_cast huv_b
    set Δ₀ := (665 : ℝ) * Real.log beta - (573 : ℝ) * Real.log 2
    set Δ₁ := (47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2
    have hΔ_real : (a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2 = (u : ℝ) * Δ₀ + (v : ℝ) * Δ₁ := by
      rw [ha_real, hb_real]; unfold Δ₀ Δ₁; ring
    have hu₀ : (759922369804 / 10 ^ 22 : ℝ) ≤
        |(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ) := by
      rw [le_div_iff₀ hap, hΔ_real]
      rcases hcases with ⟨hu_le, hv_ge⟩ | ⟨hu_ge, hv_le⟩
      · have huR : (u : ℝ) ≤ 0 := by exact_mod_cast hu_le
        have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge
        have hneg : (u : ℝ) * Δ₀ + (v : ℝ) * Δ₁ < 0 := by nlinarith
        rw [abs_of_neg hneg, ha_real]
        have h1 : (0 : ℝ) ≤ (-(u : ℝ)) * Δ₀ := by nlinarith
        have h2 : (47468 : ℝ) * (759922369804 / 10 ^ 22) ≤ -Δ₁ := by linarith
        have h3 : (v : ℝ) * ((47468 : ℝ) * (759922369804 / 10 ^ 22)) ≤ (v : ℝ) * (-Δ₁) := by nlinarith
        have h4 : (u : ℝ) * 665 ≤ 0 := by linarith
        linarith
      · have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
        have hvR : (v : ℝ) ≤ 0 := by exact_mod_cast hv_le
        have hpos' : 0 < (u : ℝ) * Δ₀ + (v : ℝ) * Δ₁ := by nlinarith
        rw [abs_of_pos hpos', ha_real]
        have h1 : (0 : ℝ) ≤ (v : ℝ) * Δ₁ := by nlinarith
        have h2 : (665 : ℝ) * (759922369804 / 10 ^ 22) ≤ Δ₀ := by linarith
        have h3 : (u : ℝ) * ((665 : ℝ) * (759922369804 / 10 ^ 22)) ≤ (u : ℝ) * Δ₀ := by nlinarith
        have h4 : (v : ℝ) * 47468 ≤ 0 := by linarith
        linarith
    exact lt_of_le_of_lt (bound_le_of_ratio_ge (by norm_num) (by norm_num) hu₀) hdiv

/-- For every finite word length `t : ℕ`, the all-`+1` cell contains the constant-error fixed point
`e* = 1 / (1 + β + β^2) ∈ (0, 1/2)`, so `oddRunArea t > 0` (hence for every fixed `r ≥ 3`, the
limiting proportion of positive odd starts with `run(n) ≥ r` is strictly positive, ruling out any
fixed-length bounded-window descent argument covering all odd starts). -/
theorem oddRunArea_pos (t : ℕ) : 0 < oddRunArea t := by
  let w : Fin t → OddDigit := fun _ => OddDigit.pos1
  let e : ℝ := 1 / (1 + beta + beta ^ 2)
  have hb1 : 1 < beta := one_lt_beta
  have hden : 3 < 1 + beta + beta ^ 2 := by nlinarith
  have hden_pos : 0 < 1 + beta + beta ^ 2 := by linarith
  have he_pos : 0 < e := div_pos one_pos hden_pos
  have he_lt : e < 1 / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have he_abs : |e| < 1 / 2 := by rw [abs_of_pos he_pos]; exact he_lt
  have hwd : ∀ j : ℕ, j < t → wordDigit w j = 1 := by
    intro j hj
    simp [wordDigit, hj, w, OddDigit.toInt]
  have hfix : ∀ m : ℕ, m < t + 2 → cellErr w e e m = e := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      match m with
      | 0 => rfl
      | 1 => rfl
      | 2 =>
        have h0 : 0 < t := by omega
        simp only [cellErr, hwd 0 h0]
        have hmul : (1 + beta + beta ^ 2) * e = 1 := mul_one_div_cancel hden_pos.ne'
        linarith
      | k + 3 =>
        have hk0 : k < t := by omega
        have hk1 : k + 1 < t := by omega
        have hprev : cellErr w e e k = e := ih k (by omega) (by omega)
        simp only [cellErr, hprev, hwd k hk0, hwd (k + 1) hk1]
        have hmul : (1 + beta + beta ^ 2) * e = 1 := mul_one_div_cancel hden_pos.ne'
        have hcube : beta ^ 3 = 6 := beta_cube
        have h1mb : (1 - beta) * (1 + beta + beta ^ 2) = -5 := by
          have : (1 - beta) * (1 + beta + beta ^ 2) = 1 - beta ^ 3 := by ring
          linarith
        have hrel : 1 - beta = -5 * e := by
          calc
            1 - beta = (1 - beta) * ((1 + beta + beta ^ 2) * e) := by rw [hmul, mul_one]
            _ = ((1 - beta) * (1 + beta + beta ^ 2)) * e := by ring
            _ = -5 * e := by rw [h1mb]
        linarith
  have hmem : (e, e) ∈ oddRunRegion t := by
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    intro m hm
    rw [hfix m hm]
    exact he_abs
  have hvol_pos : 0 < volume (oddRunRegion t) :=
    (oddRunRegion_isOpen t).measure_pos volume ⟨(e, e), hmem⟩
  have hsq : volume openErrSquare = 1 := by
    rw [openErrSquare, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo]
    have : (1 / 2 : ℝ) - -(1 / 2) = 1 := by norm_num
    rw [this, ENNReal.ofReal_one, one_mul]
  have hvol_lt_top : volume (oddRunRegion t) < ⊤ :=
    lt_of_le_of_lt (measure_mono (oddRunRegion_subset_openErrSquare t)) (by rw [hsq]; simp)
  exact ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne

/-! ## Section 2: Draft 2 Headline Alignment Theorems (1-to-1 with Draft 2) -/

/-- **Draft 2 Proposition 1 (`prop:cube-criterion`, 100% unconditional pure-kernel):**
For every odd `n ≥ 1`, `n * 6^(1/3)` is never a half-integer, `T n` is the unique nearest integer
to `n * 6^(1/3)` (agreeing with Mathlib `round`), for every `m ≥ 1`,
`T n = m ↔ (2 m - 1)^3 < 48 n^3 ∧ 48 n^3 < (2 m + 1)^3`, and literally
`T n = ⌊(⌊(48 n^3)^(1/3)⌋ + 1) / 2⌋ = ⌊(icbrt (48 n^3) + 1) / 2⌋`. -/
theorem paper_prop1_cube_criterion :
    ∀ n : ℕ, Odd n → 1 ≤ n →
      (∀ k : ℤ, (n : ℝ) * beta ≠ (k : ℝ) + 1 / 2) ∧
      ((T n : ℤ) = round ((n : ℝ) * beta) ∧
        ∀ k : ℤ, k ≠ (T n : ℤ) →
          |((T n : ℕ) : ℝ) - (n : ℝ) * beta| < |(k : ℝ) - (n : ℝ) * beta|) ∧
      (∀ m : ℕ, 1 ≤ m →
        (T n = m ↔ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3)) ∧
      T n = (Nat.floor (((48 * n ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) + 1) / 2 ∧
      T n = (icbrt (48 * n ^ 3) + 1) / 2 := by
  intro n hodd hn
  refine ⟨fun k => mul_beta_ne_half_int n k,
    ⟨T_odd_eq_round hodd hn, fun k hk => T_odd_unique_nearest_int hodd hn k hk⟩,
    fun m hm => T_odd_eq_iff_cube hodd hn hm,
    T_odd_eq_natFloor_formula hodd,
    by rw [T_odd hodd, oddStep]⟩

/-- **Draft 2 Theorem 2 (`thm:hidden-3n`, 100% unconditional pure-kernel):**
1. Whenever `n`, `T n`, and `T^[2] n` are odd (`n ≥ 1`), `T^[3] n = 6 n + d` with
   `d = β^2 e(n) + β e(T n) + e(T^[2] n) ∈ {-3, -2, -1, 0, 1, 2, 3}`; when `d = 0`, `T^[3] n = 6 n`
   is even and `T^[4] n = 3 n` is odd.
2. For every odd `n ≥ 1` and `j ≥ 1`, executing `j` consecutive `d = 0` tripling blocks
   `n → ⋯ → 3 n → ⋯ → 3^j n` forces `|e(n)| < 1 / (2 · 3^(j - 1))`; since `e(n) ≠ 0`, no orbit
   remains in the `3n` channel indefinitely. -/
theorem paper_thm2_hidden_3n :
    (∀ n : ℕ, 1 ≤ n → Odd n → Odd (T n) → Odd (T^[2] n) →
      (∃ d : ℤ, d ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) ∧
        (T^[3] n : ℤ) = 6 * (n : ℤ) + d ∧
        (d : ℝ) = beta ^ 2 * err n + beta * err (T n) + err (T^[2] n)) ∧
      (T^[3] n = 6 * n → Even (T^[3] n) ∧ T^[4] n = 3 * n ∧ Odd (T^[4] n))) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n →
      (∀ j : ℕ, 1 ≤ j →
        ((∀ r : ℕ, r < j → IsTriplingBlock (T^[4 * r] n)) ↔ ExecutesTriplingPasses n j) ∧
        (ExecutesTriplingPasses n j →
          (∀ r : ℕ, r ≤ j → T^[4 * r] n = 3 ^ r * n) ∧
          |err n| < 1 / (2 * (3 : ℝ) ^ (j - 1)))) ∧
      err n ≠ 0 ∧
      (¬ ∀ j : ℕ, ExecutesTriplingPasses n j) ∧
      (¬ ∀ r : ℕ, IsTriplingBlock (T^[4 * r] n))) := by
  refine ⟨fun n hn h0 h1 h2 => ⟨three_odd_steps_offset_mem hn h0 h1 h2,
    fun hd0 => three_odd_steps_d_zero h0 hd0⟩, ?_⟩
  intro n hn _
  refine ⟨fun j hj => ⟨?_, fun hex => ⟨executesTriplingPasses_orbit hex,
    tripling_passes_error_bound hn hj hex⟩⟩,
    err_ne_zero hn, no_infinite_3n_channel hn, no_infinite_3n_channel_orbit hn⟩
  constructor
  · exact executesTriplingPasses_of_orbit
  · intro hex r hr
    rw [executesTriplingPasses_orbit hex r (le_of_lt hr)]
    exact hex r hr

/-- **Draft 2 Proposition 3 (`prop:easy-descents`, 100% unconditional pure-kernel):**
For every odd `n ≥ 3`:
1. if `T n` is even, then `T^[2] n < n`;
2. if `T n` is odd and `4 ∣ T^[2] n`, then `T^[4] n < n`. -/
theorem paper_prop3_easy_descents :
    ∀ n : ℕ, Odd n → 3 ≤ n →
      (Even (T n) → T^[2] n < n) ∧
      (Odd (T n) → 4 ∣ T^[2] n → T^[4] n < n) := by
  intro n hodd hn
  exact ⟨fun hev => easy_descent_two_steps hodd hn hev,
    fun hodd1 hdvd => easy_descent_four_steps hodd hn hodd1 hdvd⟩

/-- **Draft 2 Theorem 4 (`thm:cycle-bound`, 100% unconditional pure-kernel):**
Every nontrivial cycle `C` (`NontrivialCycle`, with least element `m`, `a` odd steps, `b` halvings,
total length `L = a + b`) satisfies `Odd m`, `3 ≤ m`, `1 ≤ a`, `1 ≤ b`, `a + b = L`,
`a log β ≠ b log 2`, the master bound `m < 1 / (2 β (1 - exp (-|a log β - b log 2| / a)))`,
the sweep consequence `S < m` and `|a log β - b log 2| < -a log (1 - 1 / (2 β S))` whenever
`1 ≤ S` and every `1 ≤ n ≤ S` reaches `1`, and the non-nearest-`b` upper bound
`m < a / (β log 2) + 1 / (2 β)`. -/
theorem paper_thm4_cycle_bound :
    ∀ C : NontrivialCycle,
      Odd C.m ∧ 3 ≤ C.m ∧ 1 ≤ C.a ∧ 1 ≤ C.b ∧ C.a + C.b = C.L ∧
      (C.a : ℝ) * Real.log beta ≠ (C.b : ℝ) * Real.log 2 ∧
      (C.m : ℝ) <
        1 / (2 * beta *
          (1 - Real.exp (-|(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)))) ∧
      (∀ S : ℕ, 1 ≤ S → (∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n) →
        S < C.m ∧
        |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| <
          -(C.a : ℝ) * Real.log (1 - 1 / (2 * beta * (S : ℝ)))) ∧
      (Real.log 2 / 2 ≤ |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| →
        (C.m : ℝ) < (C.a : ℝ) / (beta * Real.log 2) + 1 / (2 * beta)) := by
  intro C
  exact ⟨C.m_odd, C.three_le_m, C.a_pos, C.b_pos, C.a_add_b,
    mul_log_beta_ne_mul_log_two C.a_pos,
    cycle_min_lt_bound C,
    fun S hS hsweep => cycle_diff_lt_of_sweep C S hS hsweep,
    fun hfar => cycle_non_nearest_bound C hfar⟩

/-- **Draft 2 Theorem 5 (`thm:odd-run-density`, 100% unconditional pure-kernel):**
For every fixed integer `r ≥ 3`, the natural density inside the odd positive integers of starts
`n = 2 k + 1` with `run(n) ≥ r` (`HasOddRun (2 k + 1) r`) equals `oddRunArea (r - 3) / 4`, where
`oddRunArea 0 = 1` (`oddRunRegion 0 = (-1/2, 1/2)^2`, giving density `1/4` at `r = 3`), and for
every `t : ℕ`, `oddRunRegion t ⊆ (-1/2, 1/2)^2` is the finite disjoint union of open convex polygon
cells `cellSet w` (each an intersection of three open strips in distinct directions, each bounded
by parallel lines, hence at most `6` sides)
whose total Euclidean area is `oddRunArea t = ∑ w, (volume (cellSet w)).toReal`. -/
theorem paper_thm5_odd_run_density :
    oddRunArea 0 = 1 ∧
    oddRunRegion 0 = openErrSquare ∧
    (∀ t : ℕ,
      0 < oddRunArea t ∧
      oddRunRegion t ⊆ openErrSquare ∧
      oddRunArea t = ∑ w : Fin t → OddDigit, (volume (cellSet w)).toReal ∧
      Pairwise (Function.onFun Disjoint (cellSet (t := t))) ∧
      ∀ w : Fin t → OddDigit,
        IsOpen (cellSet w) ∧
        Convex ℝ (cellSet w) ∧
        cellSet w ⊆ openErrSquare ∧
        ∃ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
          cellSet w =
            {p : ℝ × ℝ |
              a₀ < p.1 ∧ p.1 < b₀ ∧
              a₁ < p.2 ∧ p.2 < b₁ ∧
              a₂ < beta ^ 2 * p.1 + beta * p.2 ∧ beta ^ 2 * p.1 + beta * p.2 < b₂}) ∧
    (∀ r : ℕ, 3 ≤ r →
      Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) r)).card : ℝ) / (N : ℝ))
        atTop (𝓝 (oddRunArea (r - 3) / 4))) ∧
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) 3)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  refine ⟨oddRunArea_zero, oddRunRegion_zero, ?_, odd_run_density_law, odd_run_density_three⟩
  intro t
  refine ⟨oddRunArea_pos t, oddRunRegion_subset_openErrSquare t, oddRunArea_eq_sum_cells t,
    cellSet_pairwiseDisjoint t, fun w =>
      ⟨cellSet_isOpen w, cellSet_convex w, cellSet_subset_openErrSquare w,
        cellSet_eq_three_strips w⟩⟩

/-- **Draft 2 Proposition 6 (`prop:kernel-checks`, 100% unconditional pure-kernel):**
Complete pure-kernel Lean 4 verification of:
1. Exact table `T(1..20)`, worked start `3` (`7` steps, stopping time `6`, peak `16`), opening `12`
   iterates of start `15` and minimality of `15` (`d = -1`), start `27` and minimality (`d = 0`),
   start `51` and minimality (`d = +1`), and start `93` and minimality (double `d = 0` channel);
2. Certified high-precision bounds on `log 2`, `log 3`, `log β`, and `β`, all five exhaustive
   cycle-floor inequalities (`L ≤ 20 → m < 88.14`, `L ≤ 400 → m < 20,952.14`,
   `L ≤ 3,000 → m < 12,574,884.79`, `L < 88,369 → m < 708,000,000` / `m > 2,000,000,001 → L ≥ 88,369`,
   and `L < 266,345 → m < 3,620,904,122` / `m > 3,621,000,001 → L ≥ 266,345`), plus sharpness
   of the critical surviving pair `(143,069, 123,276)` (`L = 266,345`, bound in
   `(10,869,697,130, 10,869,697,132)`);
3. All five negative-mutation controls (Controls #1–#5: floor sibling cycles `{1}` and length `24`
   at `11`, ceiling sibling 2-cycles `{3, 6}` and `{5, 10}`, perturbed `T 3 ≠ 6` cube-bracket
   failure, sharpness `d = +3` at `4,831`, and `88,369`-step bracket inside
   `(2,000,000,001, 3,621,000,001)`);
4. Equivalence of Conjecture 9 (`CubeRoot6Conjecture`) with absence of nontrivial cycles plus
   boundedness of every orbit. -/
theorem paper_prop6_kernel_checks :
    ([T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, T 9, T 10,
      T 11, T 12, T 13, T 14, T 15, T 16, T 17, T 18, T 19, T 20] =
      [2, 1, 5, 2, 9, 3, 13, 4, 16, 5, 20, 6, 24, 7, 27, 8, 31, 9, 35, 10]) ∧
    ([T^[0] 3, T^[1] 3, T^[2] 3, T^[3] 3, T^[4] 3, T^[5] 3, T^[6] 3, T^[7] 3] =
      [3, 5, 9, 16, 8, 4, 2, 1] ∧ ReachesOne 3 ∧
      (T^[6] 3 < 3 ∧ ∀ k : ℕ, 1 ≤ k → k < 6 → 3 ≤ T^[k] 3) ∧
      (∀ k : ℕ, k ≤ 7 → T^[k] 3 ≤ 16)) ∧
    ([T^[0] 15, T^[1] 15, T^[2] 15, T^[3] 15, T^[4] 15, T^[5] 15,
      T^[6] 15, T^[7] 15, T^[8] 15, T^[9] 15, T^[10] 15, T^[11] 15] =
      [15, 27, 49, 89, 162, 81, 147, 267, 485, 881, 1601, 2909] ∧
      (T^[3] 15 : ℤ) - 6 * 15 = -1 ∧
      ∀ n : ℕ, Odd n → n < 15 → ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) - 1)) ∧
    ([T^[0] 27, T^[1] 27, T^[2] 27, T^[3] 27, T^[4] 27] = [27, 49, 89, 162, 81] ∧
      IsTriplingBlock 27 ∧ T^[3] 27 = 6 * 27 ∧ T^[4] 27 = 3 * 27 ∧
      ∀ n : ℕ, Odd n → n < 27 → ¬ IsTriplingBlock n) ∧
    ([T^[0] 51, T^[1] 51, T^[2] 51, T^[3] 51] = [51, 93, 169, 307] ∧
      (T^[3] 51 : ℤ) - 6 * 51 = 1 ∧
      ∀ n : ℕ, Odd n → n < 51 → ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) + 1)) ∧
    ([T^[0] 93, T^[1] 93, T^[2] 93, T^[3] 93, T^[4] 93,
      T^[5] 93, T^[6] 93, T^[7] 93, T^[8] 93] =
      [93, 169, 307, 558, 279, 507, 921, 1674, 837] ∧
      ExecutesTriplingPasses 93 2 ∧ T^[4] 93 = 3 * 93 ∧ T^[8] 93 = 9 * 93 ∧
      ∀ n : ℕ, Odd n → n < 93 → ¬ ExecutesTriplingPasses n 2) ∧
    ((693147180559945309417 : ℝ) / 10 ^ 21 ≤ Real.log 2 ∧
        Real.log 2 ≤ (693147180559945309418 : ℝ) / 10 ^ 21) ∧
    ((1098612288668109691395 : ℝ) / 10 ^ 21 ≤ Real.log 3 ∧
        Real.log 3 ≤ (1098612288668109691396 : ℝ) / 10 ^ 21) ∧
    ((1791759469228055000812 : ℝ) / (3 * 10 ^ 21) ≤ Real.log beta ∧
        Real.log beta ≤ (1791759469228055000814 : ℝ) / (3 * 10 ^ 21)) ∧
    ((1817120592832 : ℝ) / 10 ^ 12 < beta ∧ beta < (1817120592833 : ℝ) / 10 ^ 12) ∧
    (∀ C : NontrivialCycle,
      (C.L ≤ 20 → (C.m : ℝ) < 8814 / 100 ∧ C.m ≤ 88) ∧
      (C.L ≤ 400 → (C.m : ℝ) < 2095214 / 100) ∧
      (C.L ≤ 3000 → (C.m : ℝ) < 1257488479 / 100) ∧
      (C.L < 88369 → (C.m : ℝ) < 708000000) ∧
      (2000000001 < C.m → 88369 ≤ C.L) ∧
      (C.L < 266345 → (C.m : ℝ) < 3620904122) ∧
      (3621000001 < C.m → 266345 ≤ C.L)) ∧
    ((∀ a b : ℕ, 1 ≤ a → a + b < 266345 →
        1 / (2 * beta *
          (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
          3620904122) ∧
      (∀ a b : ℕ, 1 ≤ a → a + b = 266345 → (a, b) ≠ (143069, 123276) →
        1 / (2 * beta *
          (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
          3620904122) ∧
      143069 + 123276 = 266345 ∧
      (10869697130 : ℝ) <
        1 / (2 * beta *
          (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069))) ∧
      1 / (2 * beta *
          (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069))) <
        10869697132) ∧
    ((T_floor 1 = 1 ∧ T_floor^[24] 11 = 11 ∧ ∀ k : ℕ, 1 ≤ k → k < 24 → T_floor^[k] 11 ≠ 11) ∧
      ((T_ceil 3 = 6 ∧ T_ceil 6 = 3) ∧ (T_ceil 5 = 10 ∧ T_ceil 10 = 5)) ∧
      (T 3 = 5 ∧ T 3 ≠ 6 ∧ ¬ ((2 * 6 - 1) ^ 3 < 48 * 3 ^ 3 ∧ 48 * 3 ^ 3 < (2 * 6 + 1) ^ 3)) ∧
      (Odd 4831 ∧ Odd (T 4831) ∧ Odd (T^[2] 4831) ∧
        T^[3] 4831 = 28989 ∧ (T^[3] 4831 : ℤ) - 6 * 4831 = 3) ∧
      ((2000000001 : ℝ) <
        1 / (2 * beta *
          (1 - Real.exp (-|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468))) ∧
        1 / (2 * beta *
          (1 - Real.exp (-|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468))) <
          3621000001)) ∧
    (CubeRoot6Conjecture ↔
      (IsEmpty NontrivialCycle ∧ ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B)) := by
  exact ⟨T_table_1_to_20, orbit_start_3,
    ⟨orbit_start_15_prefix.1, orbit_start_15_prefix.2, smallest_neg_one_block_15.2⟩,
    ⟨orbit_start_27_tripling.1, orbit_start_27_tripling.2.1, orbit_start_27_tripling.2.2.1,
      orbit_start_27_tripling.2.2.2, smallest_triplingBlock_27.2⟩,
    ⟨orbit_start_51_pos_one.1, orbit_start_51_pos_one.2, smallest_pos_one_block_51.2⟩,
    ⟨orbit_start_93_double_tripling.1, orbit_start_93_double_tripling.2.1,
      orbit_start_93_double_tripling.2.2.1, orbit_start_93_double_tripling.2.2.2,
      smallest_double_triplingPass_93.2⟩,
    log_two_bounds, log_three_bounds, log_beta_bounds, beta_tight_bounds,
    fun C => ⟨fun h => ⟨cycle_min_lt_of_length_le_20 C h, cycle_min_le_88_of_length_le_20 C h⟩,
      cycle_min_lt_of_length_le_400 C, cycle_min_lt_of_length_le_3000 C,
      cycle_min_lt_of_length_lt_88369 C, cycle_length_ge_88369_of_min_gt C,
      cycle_min_lt_of_length_lt_266345 C, cycle_length_ge_266345_of_min_gt C⟩,
    ⟨cycle_bound_free_pair_floor_266345.1, cycle_bound_free_pair_floor_266345.2,
      cycle_floor_266345_critical_pair.1, cycle_floor_266345_critical_pair.2.1,
      cycle_floor_266345_critical_pair.2.2⟩,
    ⟨⟨mutation_control_1_floor_cycles.1, floor_cycle_11_least_period_24.1,
        floor_cycle_11_least_period_24.2⟩,
      mutation_control_2_ceil_cycles,
      mutation_control_3_cube_bracket, mutation_control_4_offset_pos_three,
      mutation_control_88369_bracket⟩,
    cubeRoot6Conjecture_iff_no_nontrivial_cycle_and_bounded⟩

/-- Open cycle-freeness conjecture: `T` admits no nontrivial periodic orbit outside `{1, 2}`. -/
def NoNontrivialCycle : Prop :=
  IsEmpty NontrivialCycle

/-- Atomic external compute-scale sweep hypothesis: every odd integer `3 ≤ n ≤ 3,621,000,001`
drops strictly below itself in finitely many steps of `T`. -/
def OddSweepUpTo3621000001 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ 3621000001 → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n

/-- **Draft 2 Proposition 7 (`prop:committed-sweep`, pure-kernel deduction from atomic external
odd stopping-time sweep certificate):**
Given ONLY the atomic external certificate that every odd integer `3 ≤ n ≤ 3,621,000,001` drops
below itself in finitely many steps, pure-kernel Lean 4 proves by strong induction that every
positive integer `1 ≤ n ≤ 3,621,000,001` reaches `1` AND every nontrivial cycle of `T` has
length `L ≥ 266,345`. Independently of the sweep, `B(a, b) < 3,620,904,122` for every pair of
natural numbers `(a, b)` with `a ≥ 1` and either `a + b < 266,345` or
`(a + b = 266,345 ∧ (a, b) ≠ (143,069, 123,276))`. The exceptional pair satisfies
`B(143069, 123276) > 3,621,000,001`. -/
theorem paper_prop7_committed_sweep
    (hsweep : OddSweepUpTo3621000001) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3621000001 → ReachesOne n) ∧
    (∀ C : NontrivialCycle, 266345 ≤ C.L) ∧
    ((∀ a b : ℕ, 1 ≤ a → a + b < 266345 →
        1 / (2 * beta *
          (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
          3620904122) ∧
      (∀ a b : ℕ, 1 ≤ a → a + b = 266345 → (a, b) ≠ (143069, 123276) →
        1 / (2 * beta *
          (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
          3620904122) ∧
      143069 + 123276 = 266345 ∧
      (3621000001 : ℝ) <
        1 / (2 * beta *
          (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069)))) := by
  have hmain := cycle_length_ge_266345_of_sweep hsweep
  have hpair := cycle_floor_266345_critical_pair
  exact ⟨hmain.1, hmain.2,
    ⟨cycle_bound_free_pair_floor_266345.1, cycle_bound_free_pair_floor_266345.2,
      hpair.1, by linarith [hpair.2.1]⟩⟩

end CubeRoot6Map
