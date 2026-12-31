/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubeRoot6Map.Defs
public import CubeRoot6Map.Hidden3n

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Worked Orbits, Minimality Witnesses, and Negative-Mutation Controls for `CubeRoot6Map`

Formalizes the concrete exact-integer verifications of **Section 1**, **Section 2 (Table 1)**,
**Proposition 6(1)**, the opening trajectory of start `15`, and **Negative-Mutation Controls #1–#4**
of Draft 1 (Control #5 is proved in `CubeRoot6Map.CycleBound`):

1. Exact values `T(1..20)` (`1→2, 2→1, 3→5, 5→9, …, 19→35, 20→10`).
2. Worked start `1` (`1 → 2 → 1`) and worked start `3` (`3 → 5 → 9 → 16 → 8 → 4 → 2 → 1`:
   `7` steps to `1`, stopping time `6`, peak `16` at step `3`, exact integer cube brackets).
3. Worked start `15` (opening `12` iterates `15 → 27 → 49 → 89 → 162 → 81 → 147 → 267 → 485 →
   881 → 1601 → 2909`, `d = -1` block). `PaperDraft2.lean` proves minimality.
4. Worked start `27` (`27 → 49 → 89 → 162 = 6·27 → 81 = 3·27`, proved smallest `d = 0` block
   among all odd starts).
5. Worked start `51` (`51 → 93 → 169 → 307 = 6·51 + 1`, `d = +1` block).
   `PaperDraft2.lean` proves minimality.
6. Worked start `93` (`93 → 169 → 307 → 558 → 279 → 507 → 921 → 1674 → 837`, proved smallest
   odd natural number executing two consecutive `d = 0` tripling passes `n → ⋯ → 3n → ⋯ → 9n`).
7. Negative-Mutation Controls #1–#4:
   * Control #1 (`T_floor`): fixed point `1` and return to `11` after `24` steps.
     `PaperDraft2.lean` proves that `24` is the least period.
   * Control #2 (`T_ceil`): cycles `{3, 6}` and `{5, 10}`.
   * Control #3 (perturbed cube bracket): `T 3 = 5 ≠ 6` and `11^3 > 48 · 3^3`.
   * Control #4 (sharpness of `|d| ≤ 3`): odd start `4831` gives `T^[3] 4831 = 28989 = 6·4831 + 3`.
-/

@[expose] public section

namespace CubeRoot6Map

/-! ## Section 1: Exact Cube-Bracket Step Helpers -/

theorem T_odd_eq_of_cube {n m : ℕ} (hmod : n % 2 = 1) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : (2 * m - 1) ^ 3 < 48 * n ^ 3) (hhi : 48 * n ^ 3 < (2 * m + 1) ^ 3) :
    T n = m :=
  (T_odd_eq_iff_cube (Nat.odd_iff.mpr hmod) hn hm).mpr ⟨hlo, hhi⟩

theorem T_floor_odd_eq_of_cube {n q : ℕ} (hmod : n % 2 = 1)
    (hlo : q ^ 3 ≤ 6 * n ^ 3) (hhi : 6 * n ^ 3 < (q + 1) ^ 3) :
    T_floor n = q := by
  unfold T_floor
  simp only [show ¬(n % 2 = 0) by omega, ↓reduceIte]
  exact (icbrt_eq_iff (6 * n ^ 3) q).mpr ⟨hlo, hhi⟩

theorem T_ceil_odd_eq_of_cube {n q : ℕ} (hmod : n % 2 = 1)
    (hlo : q ^ 3 ≤ 6 * n ^ 3) (hhi : 6 * n ^ 3 < (q + 1) ^ 3) :
    T_ceil n = q + 1 := by
  unfold T_ceil
  simp only [show ¬(n % 2 = 0) by omega, ↓reduceIte]
  rw [(icbrt_eq_iff (6 * n ^ 3) q).mpr ⟨hlo, hhi⟩]

theorem T_floor_two_mul (k : ℕ) : T_floor (2 * k) = k := by
  unfold T_floor
  simp

theorem T_ceil_two_mul (k : ℕ) : T_ceil (2 * k) = k := by
  unfold T_ceil
  simp

/-! ## Section 2: First Twenty Values `T(1..20)` and Worked Starts `1` and `3` -/

theorem T_3 : T 3 = 5 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_5 : T 5 = 9 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_7 : T 7 = 13 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_9 : T 9 = 16 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_11 : T 11 = 20 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_13 : T 13 = 24 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_15 : T 15 = 27 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_17 : T 17 = 31 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_19 : T 19 = 35 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact table of `T(1..20)` matching Section 2 and the current `compute.py`. -/
theorem T_table_1_to_20 :
    [T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, T 9, T 10,
     T 11, T 12, T 13, T 14, T 15, T 16, T 17, T 18, T 19, T 20] =
    [2, 1, 5, 2, 9, 3, 13, 4, 16, 5, 20, 6, 24, 7, 27, 8, 31, 9, 35, 10] := by
  simp only [T_one, T_two, T_3, T_5, T_7, T_9, T_11, T_13, T_15, T_17, T_19,
    show T 4 = 2 from T_two_mul 2, show T 6 = 3 from T_two_mul 3,
    show T 8 = 4 from T_two_mul 4, show T 10 = 5 from T_two_mul 5,
    show T 12 = 6 from T_two_mul 6, show T 14 = 7 from T_two_mul 7,
    show T 16 = 8 from T_two_mul 8, show T 18 = 9 from T_two_mul 9,
    show T 20 = 10 from T_two_mul 10]

/-- **Worked Example 1 (Table 1 — Start `3`):**
`3 → 5 → 9 → 16 → 8 → 4 → 2 → 1` (`7` steps to `1`, stopping time `6`, peak `16` at step `3`). -/
theorem orbit_start_3 :
    [T^[0] 3, T^[1] 3, T^[2] 3, T^[3] 3, T^[4] 3, T^[5] 3, T^[6] 3, T^[7] 3] =
      [3, 5, 9, 16, 8, 4, 2, 1] ∧
    ReachesOne 3 ∧
    (T^[6] 3 < 3 ∧ ∀ k : ℕ, 1 ≤ k → k < 6 → 3 ≤ T^[k] 3) ∧
    (∀ k : ℕ, k ≤ 7 → T^[k] 3 ≤ 16) := by
  have h0 : T^[0] 3 = 3 := rfl
  have h1 : T^[1] 3 = 5 := T_3
  have h2 : T^[2] 3 = 9 := by change T (T 3) = 9; rw [T_3, T_5]
  have h3 : T^[3] 3 = 16 := by change T (T^[2] 3) = 16; rw [h2, T_9]
  have h4 : T^[4] 3 = 8 := by change T (T^[3] 3) = 8; rw [h3]; exact T_two_mul 8
  have h5 : T^[5] 3 = 4 := by change T (T^[4] 3) = 4; rw [h4]; exact T_two_mul 4
  have h6 : T^[6] 3 = 2 := by change T (T^[5] 3) = 2; rw [h5]; exact T_two_mul 2
  have h7 : T^[7] 3 = 1 := by change T (T^[6] 3) = 1; rw [h6]; exact T_two
  refine ⟨by rw [h0, h1, h2, h3, h4, h5, h6, h7], ⟨7, h7⟩, ⟨by omega, ?_⟩, ?_⟩
  · intro k hk1 hk6
    interval_cases k <;> omega
  · intro k hk7
    interval_cases k <;> omega

/-! ## Section 3: Worked Hidden-`3n` Starts (`15`, `27`, `51`, `93`) and Minimality -/

theorem T_27 : T 27 = 49 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_49 : T 49 = 89 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_89 : T 89 = 162 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_81 : T 81 = 147 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_147 : T 147 = 267 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_267 : T 267 = 485 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_485 : T 485 = 881 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_881 : T 881 = 1601 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_1601 : T 1601 = 2909 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Opening 12 iterates of start `15` and its initial `d = -1` block `15 → 27 → 49 → 89 = 6·15 - 1`. -/
theorem orbit_start_15_prefix :
    [T^[0] 15, T^[1] 15, T^[2] 15, T^[3] 15, T^[4] 15, T^[5] 15,
     T^[6] 15, T^[7] 15, T^[8] 15, T^[9] 15, T^[10] 15, T^[11] 15] =
      [15, 27, 49, 89, 162, 81, 147, 267, 485, 881, 1601, 2909] ∧
    (T^[3] 15 : ℤ) - 6 * 15 = -1 := by
  have h0 : T^[0] 15 = 15 := rfl
  have h1 : T^[1] 15 = 27 := T_15
  have h2 : T^[2] 15 = 49 := by change T (T^[1] 15) = 49; rw [h1, T_27]
  have h3 : T^[3] 15 = 89 := by change T (T^[2] 15) = 89; rw [h2, T_49]
  have h4 : T^[4] 15 = 162 := by change T (T^[3] 15) = 162; rw [h3, T_89]
  have h5 : T^[5] 15 = 81 := by change T (T^[4] 15) = 81; rw [h4]; exact T_two_mul 81
  have h6 : T^[6] 15 = 147 := by change T (T^[5] 15) = 147; rw [h5, T_81]
  have h7 : T^[7] 15 = 267 := by change T (T^[6] 15) = 267; rw [h6, T_147]
  have h8 : T^[8] 15 = 485 := by change T (T^[7] 15) = 485; rw [h7, T_267]
  have h9 : T^[9] 15 = 881 := by change T (T^[8] 15) = 881; rw [h8, T_485]
  have h10 : T^[10] 15 = 1601 := by change T (T^[9] 15) = 1601; rw [h9, T_881]
  have h11 : T^[11] 15 = 2909 := by change T (T^[10] 15) = 2909; rw [h10, T_1601]
  refine ⟨by rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11], by omega⟩

/-- **Worked Example 2 (Start `27` — Hidden `3n` Block):**
`27 → 49 → 89 → 162 = 6 · 27 → 81 = 3 · 27`, so `IsTriplingBlock 27` holds. -/
theorem orbit_start_27_tripling :
    [T^[0] 27, T^[1] 27, T^[2] 27, T^[3] 27, T^[4] 27] = [27, 49, 89, 162, 81] ∧
    IsTriplingBlock 27 ∧
    T^[3] 27 = 6 * 27 ∧
    T^[4] 27 = 3 * 27 := by
  have h0 : T^[0] 27 = 27 := rfl
  have h1 : T^[1] 27 = 49 := T_27
  have h2 : T^[2] 27 = 89 := by change T (T^[1] 27) = 89; rw [h1, T_49]
  have h3 : T^[3] 27 = 162 := by change T (T^[2] 27) = 162; rw [h2, T_89]
  have h4 : T^[4] 27 = 81 := by change T (T^[3] 27) = 81; rw [h3]; exact T_two_mul 81
  refine ⟨by rw [h0, h1, h2, h3, h4], ?_, by omega, by omega⟩
  exact ⟨⟨13, rfl⟩, by rw [show T 27 = 49 from T_27]; exact ⟨24, rfl⟩,
    by rw [h2]; exact ⟨44, rfl⟩, by omega⟩

theorem T_51 : T 51 = 93 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_93 : T 93 = 169 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_169 : T 169 = 307 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_307 : T 307 = 558 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_279 : T 279 = 507 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_507 : T 507 = 921 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem T_921 : T 921 = 1674 :=
  T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Worked `d = +1` block: `51 → 93 → 169 → 307 = 6 · 51 + 1`. -/
theorem orbit_start_51_pos_one :
    [T^[0] 51, T^[1] 51, T^[2] 51, T^[3] 51] = [51, 93, 169, 307] ∧
    (T^[3] 51 : ℤ) - 6 * 51 = 1 := by
  have h0 : T^[0] 51 = 51 := rfl
  have h1 : T^[1] 51 = 93 := T_51
  have h2 : T^[2] 51 = 169 := by change T (T^[1] 51) = 169; rw [h1, T_93]
  have h3 : T^[3] 51 = 307 := by change T (T^[2] 51) = 307; rw [h2, T_169]
  exact ⟨by rw [h0, h1, h2, h3], by omega⟩

/-- **Worked Example 2 (Start `93` — Double `3n` Channel):**
`93 → 169 → 307 → 558 → 279 → 507 → 921 → 1674 → 837` executes `2` consecutive `d = 0` passes
(`279 = 3 · 93`, `837 = 9 · 93`). -/
theorem orbit_start_93_double_tripling :
    [T^[0] 93, T^[1] 93, T^[2] 93, T^[3] 93, T^[4] 93,
     T^[5] 93, T^[6] 93, T^[7] 93, T^[8] 93] =
      [93, 169, 307, 558, 279, 507, 921, 1674, 837] ∧
    ExecutesTriplingPasses 93 2 ∧
    T^[4] 93 = 3 * 93 ∧
    T^[8] 93 = 9 * 93 := by
  have h0 : T^[0] 93 = 93 := rfl
  have h1 : T^[1] 93 = 169 := T_93
  have h2 : T^[2] 93 = 307 := by change T (T^[1] 93) = 307; rw [h1, T_169]
  have h3 : T^[3] 93 = 558 := by change T (T^[2] 93) = 558; rw [h2, T_307]
  have h4 : T^[4] 93 = 279 := by change T (T^[3] 93) = 279; rw [h3]; exact T_two_mul 279
  have h5 : T^[5] 93 = 507 := by change T (T^[4] 93) = 507; rw [h4, T_279]
  have h6 : T^[6] 93 = 921 := by change T (T^[5] 93) = 921; rw [h5, T_507]
  have h7 : T^[7] 93 = 1674 := by change T (T^[6] 93) = 1674; rw [h6, T_921]
  have h8 : T^[8] 93 = 837 := by change T (T^[7] 93) = 837; rw [h7]; exact T_two_mul 837
  have hblk0 : IsTriplingBlock (3 ^ 0 * 93) := by
    simp only [pow_zero, one_mul]
    exact ⟨⟨46, rfl⟩, by rw [show T 93 = 169 from T_93]; exact ⟨84, rfl⟩,
      by rw [h2]; exact ⟨153, rfl⟩, by omega⟩
  have hblk1 : IsTriplingBlock (3 ^ 1 * 93) := by
    have h279 : 3 ^ 1 * 93 = 279 := by norm_num
    rw [h279]
    have ht1 : T 279 = 507 := T_279
    have ht2 : T^[2] 279 = 921 := by change T (T 279) = 921; rw [ht1, T_507]
    have ht3 : T^[3] 279 = 1674 := by change T (T^[2] 279) = 1674; rw [ht2, T_921]
    exact ⟨⟨139, rfl⟩, by rw [ht1]; exact ⟨253, rfl⟩, by rw [ht2]; exact ⟨460, rfl⟩, by omega⟩
  refine ⟨by rw [h0, h1, h2, h3, h4, h5, h6, h7, h8], ?_, by omega, by omega⟩
  intro r hr
  interval_cases r
  · exact hblk0
  · exact hblk1

/-! ### Verified Minimality Checker for `IsTriplingBlock` and `ExecutesTriplingPasses · 2` -/

private def cubeOk (n m : ℕ) : Bool :=
  decide (n % 2 = 1 ∧ 1 ≤ n ∧ 1 ≤ m ∧ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3)

private theorem T_eq_of_cubeOk {n m : ℕ} (h : cubeOk n m = true) : T n = m := by
  unfold cubeOk at h
  have h' := of_decide_eq_true h
  exact T_odd_eq_of_cube h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2

/-- Pure-kernel witness checker certifying that `n` is NOT a `d = 0` tripling block. -/
private def checkNotTripling (n m1 m2 m3 : ℕ) : Bool :=
  cubeOk n m1 &&
    if m1 % 2 == 0 then true
    else cubeOk m1 m2 &&
      if m2 % 2 == 0 then true
      else cubeOk m2 m3 && decide (m3 ≠ 6 * n)

private theorem not_isTriplingBlock_of_check {n m1 m2 m3 : ℕ}
    (h : checkNotTripling n m1 m2 m3 = true) : ¬ IsTriplingBlock n := by
  unfold checkNotTripling at h
  simp only [Bool.and_eq_true] at h
  have ht1 : T n = m1 := T_eq_of_cubeOk h.1
  intro hblk
  by_cases hm1 : m1 % 2 = 0
  · have hodd1 := Nat.odd_iff.mp hblk.2.1
    rw [ht1] at hodd1
    omega
  · have hm1_beq : (m1 % 2 == 0) = false := beq_false_of_ne hm1
    have hrest := h.2
    rw [hm1_beq] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
    have ht2 : T^[2] n = m2 := by change T (T n) = m2; rw [ht1]; exact T_eq_of_cubeOk hrest.1
    by_cases hm2 : m2 % 2 = 0
    · have hodd2 := Nat.odd_iff.mp hblk.2.2.1
      rw [ht2] at hodd2
      omega
    · have hm2_beq : (m2 % 2 == 0) = false := beq_false_of_ne hm2
      have hrest2 := hrest.2
      rw [hm2_beq] at hrest2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest2
      have ht3 : T^[3] n = m3 := by
        change T (T^[2] n) = m3; rw [ht2]; exact T_eq_of_cubeOk hrest2.1
      have hne : m3 ≠ 6 * n := of_decide_eq_true hrest2.2
      exact hne (by rw [← ht3]; exact hblk.2.2.2)

private def witnessesBelow93 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 0, 0), (3, 5, 9, 16), (5, 9, 16, 0), (7, 13, 24, 0), (9, 16, 0, 0),
   (11, 20, 0, 0), (13, 24, 0, 0), (15, 27, 49, 89), (17, 31, 56, 0), (19, 35, 64, 0),
   (21, 38, 0, 0), (23, 42, 0, 0), (25, 45, 82, 0),
   (29, 53, 96, 0), (31, 56, 0, 0), (33, 60, 0, 0), (35, 64, 0, 0), (37, 67, 122, 0),
   (41, 75, 136, 0), (43, 78, 0, 0), (45, 82, 0, 0), (47, 85, 154, 0), (49, 89, 162, 0),
   (51, 93, 169, 307), (53, 96, 0, 0), (55, 100, 0, 0), (57, 104, 0, 0), (59, 107, 194, 0),
   (61, 111, 202, 0), (63, 114, 0, 0), (65, 118, 0, 0), (67, 122, 0, 0), (69, 125, 227, 412),
   (71, 129, 234, 0), (73, 133, 242, 0), (75, 136, 0, 0), (77, 140, 0, 0), (79, 144, 0, 0),
   (81, 147, 267, 485), (83, 151, 274, 0), (85, 154, 0, 0), (87, 158, 0, 0), (89, 162, 0, 0),
   (91, 165, 300, 0),
   (117, 213, 387, 703)]

private theorem witnessesBelow93_ok :
    witnessesBelow93.all (fun t => checkNotTripling t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private theorem not_isTriplingBlock_of_mem_witnesses {n : ℕ}
    (hmem : ∃ m1 m2 m3, (n, m1, m2, m3) ∈ witnessesBelow93) : ¬ IsTriplingBlock n := by
  rcases hmem with ⟨m1, m2, m3, hm⟩
  exact not_isTriplingBlock_of_check (List.all_eq_true.mp witnessesBelow93_ok _ hm)

private theorem odd_lt_93_not_tripling {n : ℕ} (hodd : Odd n) (hlt : n < 93)
    (hne27 : n ≠ 27) (hne39 : n ≠ 39) : ¬ IsTriplingBlock n := by
  rcases hodd with ⟨k, rfl⟩
  have hk : k < 46 := by omega
  have hmem : ∃ m1 m2 m3, (2 * k + 1, m1, m2, m3) ∈ witnessesBelow93 := by
    have hcov : ∀ k < 46, 2 * k + 1 ≠ 27 → 2 * k + 1 ≠ 39 →
        witnessesBelow93.any (fun t => t.1 == 2 * k + 1) = true := by
      decide
    have hany := hcov k hk hne27 hne39
    obtain ⟨⟨a, b, c, d⟩, hmem_list, heq⟩ := List.any_eq_true.mp hany
    have ha : a = 2 * k + 1 := eq_of_beq heq
    subst ha
    exact ⟨b, c, d, hmem_list⟩
  exact not_isTriplingBlock_of_mem_witnesses hmem

/-- **Proposition 6(1) Minimality:** `27` is the smallest odd natural number with a `d = 0` tripling
block (`IsTriplingBlock 27` and `¬ IsTriplingBlock n` for all odd `n < 27`). -/
theorem smallest_triplingBlock_27 :
    IsTriplingBlock 27 ∧ ∀ n : ℕ, Odd n → n < 27 → ¬ IsTriplingBlock n := by
  refine ⟨orbit_start_27_tripling.2.1, fun n hodd hlt => ?_⟩
  exact odd_lt_93_not_tripling hodd (by omega) (by omega) (by omega)

/-- **Proposition 6(1) Minimality:** `93` is the smallest odd natural number executing two consecutive
`d = 0` tripling passes (`ExecutesTriplingPasses 93 2` and `¬ ExecutesTriplingPasses n 2` for
all odd `n < 93`). -/
theorem smallest_double_triplingPass_93 :
    ExecutesTriplingPasses 93 2 ∧ ∀ n : ℕ, Odd n → n < 93 → ¬ ExecutesTriplingPasses n 2 := by
  refine ⟨orbit_start_93_double_tripling.2.1, fun n hodd hlt hex => ?_⟩
  have hblk0 : IsTriplingBlock n := by simpa using hex 0 (by omega)
  have hblk1 : IsTriplingBlock (3 * n) := by simpa using hex 1 (by omega)
  by_cases h27 : n = 27
  · subst h27
    exact odd_lt_93_not_tripling ⟨40, rfl⟩ (by omega) (by omega) (by omega) hblk1
  · by_cases h39 : n = 39
    · subst h39
      have h117 : ∃ m1 m2 m3, (3 * 39, m1, m2, m3) ∈ witnessesBelow93 :=
        ⟨213, 387, 703, by decide⟩
      exact not_isTriplingBlock_of_mem_witnesses h117 hblk1
    · exact odd_lt_93_not_tripling hodd hlt h27 h39 hblk0

/-! ## Section 4: Negative-Mutation Controls #1–#4 (Section 4.3) -/

/-- **Negative-Mutation Control #1 (`T_floor`):**
The floor sibling halves even natural numbers and sends odd natural numbers `n` to
`⌊n · 6^(1/3)⌋`. It fixes `1`, and the orbit of `11` returns to `11` after `24` steps. -/
theorem mutation_control_1_floor_cycles :
    T_floor 1 = 1 ∧ T_floor^[24] 11 = 11 := by
  constructor
  · exact T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
  · have h1 : T_floor 11 = 19 := T_floor_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num)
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
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]

/-- **Negative-Mutation Control #2 (`T_ceil`):**
The ceiling sibling halves even natural numbers and sends odd natural numbers `n` to
`⌈n · 6^(1/3)⌉`. It has 2-cycles `{3, 6}` and `{5, 10}`. -/
theorem mutation_control_2_ceil_cycles :
    (T_ceil 3 = 6 ∧ T_ceil 6 = 3) ∧ (T_ceil 5 = 10 ∧ T_ceil 10 = 5) := by
  exact ⟨⟨T_ceil_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num), T_ceil_two_mul 3⟩,
    ⟨T_ceil_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num), T_ceil_two_mul 5⟩⟩

/-- **Negative-Mutation Control #3 (Cube-Bracket Sensitivity):**
Perturbing `T 3 = 5` to `6` violates `(2m - 1)^3 < 48 · 3^3 < (2m + 1)^3` (`11^3 = 1331 > 1296`). -/
theorem mutation_control_3_cube_bracket :
    T 3 = 5 ∧ T 3 ≠ 6 ∧ ¬ ((2 * 6 - 1) ^ 3 < 48 * 3 ^ 3 ∧ 48 * 3 ^ 3 < (2 * 6 + 1) ^ 3) := by
  refine ⟨T_3, by rw [T_3]; omega, ?_⟩
  omega

/-- **Negative-Mutation Control #4 (Sharpness of `|d| ≤ 3` in Theorem 2):**
Tightening `|d| ≤ 3` to `|d| ≤ 2` fails at odd start `4831`: `4831 → 8779 → 15953 → 28989 = 6·4831 + 3`. -/
theorem mutation_control_4_offset_pos_three :
    Odd 4831 ∧ Odd (T 4831) ∧ Odd (T^[2] 4831) ∧
    T^[3] 4831 = 28989 ∧ (T^[3] 4831 : ℤ) - 6 * 4831 = 3 := by
  have h1 : T 4831 = 8779 :=
    T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : T 8779 = 15953 :=
    T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : T 15953 = 28989 :=
    T_odd_eq_of_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht2 : T^[2] 4831 = 15953 := by change T (T 4831) = 15953; rw [h1, h2]
  have ht3 : T^[3] 4831 = 28989 := by change T (T^[2] 4831) = 28989; rw [ht2, h3]
  refine ⟨⟨2415, rfl⟩, by rw [h1]; exact ⟨4389, rfl⟩, by rw [ht2]; exact ⟨7976, rfl⟩, ht3, by omega⟩

end CubeRoot6Map
