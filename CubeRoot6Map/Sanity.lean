/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity and Non-Vacuity Calibration Suite for `CubeRoot6Map`

Self-contained pure-kernel hypothesis-satisfiability witnesses, open-problem conditional
equivalence receipt, and affirmative/negative definition calibration tests checking
the declarations specified in `Challenge.lean` (which intentionally holds 7 `sorry`
specification placeholders per the Palomar Comparator interface). All theorems in this
file, `Solution.lean`, and the `CubeRoot6Map` library compile with zero `sorry` and
standard axioms only.
-/

@[expose] public section

namespace CubeRoot6MapSanity

open CubeRoot6Map MeasureTheory

/-! ### Private Self-Contained Helpers for Calibration Proofs -/

private theorem icbrtSearch_spec (x lo hi : ℕ)
    (hlo : lo ^ 3 ≤ x) (hhi : x < hi ^ 3) (hlt : lo < hi) :
    (icbrtSearch x lo hi) ^ 3 ≤ x ∧ x < (icbrtSearch x lo hi + 1) ^ 3 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h d ih =>
    rw [icbrtSearch]
    by_cases h1 : lo + 1 < hi
    · simp only [h1, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hlo_lt_mid : lo < mid := by omega
      have hmid_lt_hi : mid < hi := by omega
      by_cases h2 : mid * mid * mid ≤ x
      · simp only [h2, ↓reduceIte]
        have hmid3 : mid ^ 3 ≤ x := by
          have : mid ^ 3 = mid * mid * mid := by ring
          omega
        exact ih (hi - mid) (by omega) mid hi hmid3 hhi hmid_lt_hi rfl
      · simp only [h2, ↓reduceIte]
        have hmid3 : x < mid ^ 3 := by
          have : mid ^ 3 = mid * mid * mid := by ring
          omega
        exact ih (mid - lo) (by omega) lo mid hlo hmid3 hlo_lt_mid rfl
    · simp only [h1, ↓reduceDIte]
      have hhi_eq : hi = lo + 1 := by omega
      rw [hhi_eq] at hhi
      exact ⟨hlo, hhi⟩

private theorem icbrt_eq_of_bounds {x q : ℕ} (hq1 : q ^ 3 ≤ x) (hq2 : x < (q + 1) ^ 3) :
    icbrt x = q := by
  have hlt : x < (x + 1) ^ 3 := by
    have : (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 := by ring
    omega
  obtain ⟨h1, h2⟩ := icbrtSearch_spec x 0 (x + 1) (by simp) hlt (Nat.succ_pos x)
  change (icbrt x) ^ 3 ≤ x at h1
  change x < (icbrt x + 1) ^ 3 at h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have hpow : (icbrt x + 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hlt' 3
    omega
  · have hpow : (q + 1) ^ 3 ≤ (icbrt x) ^ 3 := Nat.pow_le_pow_left hgt' 3
    omega

private theorem beta_cube_local : beta ^ 3 = 6 := by
  unfold beta
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem beta_nonneg_local : (0 : ℝ) ≤ beta :=
  Real.rpow_nonneg (by norm_num) _

private theorem T_one_local : T 1 = 2 := by
  unfold T oddStep
  have hc : icbrt (48 * 1 ^ 3) = 3 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

private theorem T_three_local : T 3 = 5 := by
  unfold T oddStep
  have hc : icbrt (48 * 3 ^ 3) = 10 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

private theorem T_five_local : T 5 = 9 := by
  unfold T oddStep
  have hc : icbrt (48 * 5 ^ 3) = 18 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

private theorem T_nine_local : T 9 = 16 := by
  unfold T oddStep
  have hc : icbrt (48 * 9 ^ 3) = 32 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

private theorem T_27_local : T 27 = 49 := by
  unfold T oddStep
  have hc : icbrt (48 * 27 ^ 3) = 98 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

private theorem T_49_local : T 49 = 89 := by
  unfold T oddStep
  have hc : icbrt (48 * 49 ^ 3) = 178 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

private theorem T_89_local : T 89 = 162 := by
  unfold T oddStep
  have hc : icbrt (48 * 89 ^ 3) = 323 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

/-! ### Hypothesis-Satisfiability Witnesses and Open-Problem Conditional Receipt -/

theorem paper_prop1_cube_criterion_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n) (_ : 1 ≤ n), True :=
  ⟨1, ⟨0, rfl⟩, le_rfl, trivial⟩

theorem paper_prop3_easy_descents_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n) (_ : 3 ≤ n), True :=
  ⟨3, ⟨1, rfl⟩, le_rfl, trivial⟩

/-- Conditional non-vacuity equivalence receipt for `paper_thm4_cycle_bound`:
its canonical non-vacuity proposition `∃ _ : NontrivialCycle, True` holds if and
only if the open cycle-freeness problem `NoNontrivialCycle` fails. -/
theorem paper_thm4_cycle_bound_cond :
    (∃ _C : NontrivialCycle, True) ↔ ¬ NoNontrivialCycle := by
  constructor
  · rintro ⟨C, _⟩ hno
    exact hno.false C
  · intro hne
    by_contra h
    exact hne ⟨fun C => h ⟨C, trivial⟩⟩

/-! ### Affirmative and Negative Definition Calibration Tests -/

theorem icbrtSearch_pos : icbrtSearch 27 0 28 = 3 :=
  icbrt_eq_of_bounds (by norm_num) (by norm_num)

theorem icbrtSearch_neg : icbrtSearch 27 0 28 ≠ 4 := by
  rw [icbrtSearch_pos]
  decide

theorem icbrt_pos : icbrt 27 = 3 :=
  icbrt_eq_of_bounds (by norm_num) (by norm_num)

theorem icbrt_neg : icbrt 27 ≠ 2 := by
  rw [icbrt_pos]
  decide

theorem oddStep_pos : oddStep 3 = 5 := by
  unfold oddStep
  have hc : icbrt (48 * 3 ^ 3) = 10 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]

theorem oddStep_neg : oddStep 3 ≠ 6 := by
  rw [oddStep_pos]
  decide

theorem T_pos : T 3 = 5 := T_three_local

theorem T_neg : T 3 ≠ 6 := by
  rw [T_three_local]
  decide

theorem T_floor_pos : T_floor 1 = 1 := by
  unfold T_floor
  have hc : icbrt (6 * 1 ^ 3) = 1 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

theorem T_floor_neg : T_floor 1 ≠ 2 := by
  rw [T_floor_pos]
  decide

theorem T_ceil_pos : T_ceil 3 = 6 := by
  unfold T_ceil
  have hc : icbrt (6 * 3 ^ 3) = 5 := icbrt_eq_of_bounds (by norm_num) (by norm_num)
  rw [hc]
  decide

theorem T_ceil_neg : T_ceil 3 ≠ 5 := by
  rw [T_ceil_pos]
  decide

theorem beta_pos_test : 1 < beta := by
  have hc := beta_cube_local
  have hb := beta_nonneg_local
  nlinarith [sq_nonneg beta]

theorem beta_neg_test : beta ≠ 2 := by
  intro h
  have hc := beta_cube_local
  rw [h] at hc
  norm_num at hc

theorem err_pos_test : err 1 = 2 - beta := by
  unfold err
  rw [T_one_local]
  norm_num

theorem err_neg_test : err 1 ≠ 0 := by
  rw [err_pos_test]
  intro h
  have : beta = 2 := by linarith
  exact beta_neg_test this

theorem reachesOne_pos : ReachesOne 1 := ⟨0, rfl⟩

private theorem T_iter_zero (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold T
    simp

theorem reachesOne_neg : ¬ ReachesOne 0 := by
  rintro ⟨k, hk⟩
  rw [T_iter_zero k] at hk
  exact absurd hk (by decide)

theorem isTriplingBlock_pos : IsTriplingBlock 27 := by
  refine ⟨⟨13, rfl⟩, ?_, ?_, ?_⟩
  · rw [T_27_local]; exact ⟨24, rfl⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, T_27_local, T_49_local]
    exact ⟨44, rfl⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, T_27_local, T_49_local,
      T_89_local]

theorem isTriplingBlock_neg : ¬ IsTriplingBlock 3 := by
  rintro ⟨_, _, _, h3⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, T_three_local,
    T_five_local, T_nine_local] at h3
  exact absurd h3 (by decide)

theorem executesTriplingPasses_pos : ExecutesTriplingPasses 27 1 := by
  intro r hr
  interval_cases r
  simpa using isTriplingBlock_pos

theorem executesTriplingPasses_neg : ¬ ExecutesTriplingPasses 3 1 := by
  intro h
  have h0 := h 0 (by decide)
  simpa using isTriplingBlock_neg h0

theorem nontrivialCycle_indices_pos (C : NontrivialCycle) :
    C.oddIndices ∪ C.evenIndices = Finset.range C.L := by
  ext i
  simp only [NontrivialCycle.oddIndices, NontrivialCycle.evenIndices,
    Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  omega

theorem nontrivialCycle_oddIndices_neg (C : NontrivialCycle) :
    C.L ∉ C.oddIndices := by
  simp [NontrivialCycle.oddIndices]

theorem nontrivialCycle_evenIndices_neg (C : NontrivialCycle) :
    C.L ∉ C.evenIndices := by
  simp [NontrivialCycle.evenIndices]

theorem nontrivialCycle_ab_pos (C : NontrivialCycle) :
    C.a + C.b = C.L := by
  unfold NontrivialCycle.a NontrivialCycle.b
  have hdisj : Disjoint C.oddIndices C.evenIndices := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [NontrivialCycle.oddIndices, NontrivialCycle.evenIndices, Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, nontrivialCycle_indices_pos C, Finset.card_range]

theorem nontrivialCycle_a_neg (C : NontrivialCycle) : C.a ≠ C.L + 1 := by
  have hle : C.a ≤ C.L := by
    have h := nontrivialCycle_ab_pos C
    omega
  omega

theorem nontrivialCycle_b_neg (C : NontrivialCycle) : C.b ≠ C.L + 1 := by
  have hle : C.b ≤ C.L := by
    have h := nontrivialCycle_ab_pos C
    omega
  omega

theorem hasOddRun_pos : HasOddRun 27 3 := by
  intro i hi
  interval_cases i
  · exact ⟨13, rfl⟩
  · rw [Function.iterate_one, T_27_local]
    exact ⟨24, rfl⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, T_27_local, T_49_local]
    exact ⟨44, rfl⟩

theorem hasOddRun_neg : ¬ HasOddRun 2 1 := by
  intro h
  rcases h 0 (by decide) with ⟨k, hk⟩
  simp only [Function.iterate_zero, id_eq] at hk
  omega

theorem oddDigit_toInt_pos : OddDigit.neg3.toInt = -3 := rfl
theorem oddDigit_toInt_neg : OddDigit.neg3.toInt ≠ 3 := by decide

theorem wordDigit_pos :
    wordDigit (fun _ : Fin 1 => OddDigit.pos1) 0 = 1 := by
  simp [wordDigit, OddDigit.toInt]

theorem wordDigit_neg :
    wordDigit (fun _ : Fin 1 => OddDigit.pos1) 1 ≠ 1 := by
  simp [wordDigit]

theorem cellErr_pos :
    cellErr (fun _ : Fin 1 => OddDigit.pos1) 0 0 0 = 0 := rfl

theorem cellErr_neg :
    cellErr (fun _ : Fin 1 => OddDigit.pos1) 0 0 2 ≠ 0 := by
  simp [cellErr, wordDigit, OddDigit.toInt]

theorem cellSet_pos :
    ((0 : ℝ), (0 : ℝ)) ∈ cellSet (Fin.elim0 : Fin 0 → OddDigit) := by
  intro m hm
  interval_cases m <;> norm_num [cellErr]

theorem cellSet_neg :
    ((1 : ℝ), (0 : ℝ)) ∉ cellSet (Fin.elim0 : Fin 0 → OddDigit) := by
  intro h
  have h0 := h 0 (by decide)
  norm_num [cellErr] at h0

private theorem oddRunRegion_zero_local : oddRunRegion 0 = openErrSquare := by
  ext p
  simp only [oddRunRegion, Set.mem_iUnion, cellSet, Set.mem_ofPred_eq, openErrSquare, Set.mem_prod,
    Set.mem_Ioo]
  constructor
  · rintro ⟨w, hw⟩
    have h0 := abs_lt.mp (hw 0 (by decide))
    have h1 := abs_lt.mp (hw 1 (by decide))
    simp only [cellErr] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Fin.elim0, fun m hm => ?_⟩
    interval_cases m
    · simpa [cellErr] using abs_lt.mpr h0
    · simpa [cellErr] using abs_lt.mpr h1

theorem oddRunRegion_pos : ((0 : ℝ), (0 : ℝ)) ∈ oddRunRegion 0 :=
  Set.mem_iUnion.mpr ⟨Fin.elim0, cellSet_pos⟩

theorem oddRunRegion_neg : ((1 : ℝ), (0 : ℝ)) ∉ oddRunRegion 0 := by
  intro h
  rw [oddRunRegion_zero_local] at h
  norm_num [openErrSquare] at h

theorem oddRunArea_pos_test : oddRunArea 0 = 1 := by
  unfold oddRunArea
  rw [oddRunRegion_zero_local, openErrSquare, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo]
  norm_num

theorem oddRunArea_neg_test : oddRunArea 0 ≠ 0 := by
  rw [oddRunArea_pos_test]
  norm_num

theorem openErrSquare_pos : ((0 : ℝ), (0 : ℝ)) ∈ openErrSquare := by
  norm_num [openErrSquare]

theorem openErrSquare_neg : ((1 : ℝ), (0 : ℝ)) ∉ openErrSquare := by
  norm_num [openErrSquare]

end CubeRoot6MapSanity
