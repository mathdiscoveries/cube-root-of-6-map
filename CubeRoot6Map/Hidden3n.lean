/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubeRoot6Map.Defs
public import Mathlib.Data.Finset.Insert

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hidden `3n` Structure, Closure of the `3n` Channel, and Elementary Descents

Formalizes **Theorem 2 (`thm:hidden-3n`)** and **Proposition 3 (`prop:easy-descents`)** of Draft 1:

1. **Three-odd-step identity (Theorem 2, Part 1):** Whenever `n`, `T n`, and `T^[2] n` are all odd
   (`n ≥ 1`), `T^[3] n = 6 n + d` with `d = β^2 e(n) + β e(T n) + e(T^[2] n) ∈ {-3, -2, -1, 0, 1, 2, 3}`
   (via `|d| < (β^2 + β + 1)/2 < 223/72 < 4`). When `d = 0`, `T^[3] n = 6 n` is even and
   `T^[4] n = 3 n` is odd.
2. **Closure of the `3n` channel (Theorem 2, Part 2):** If an odd integer `n ≥ 1` executes `j ≥ 1`
   consecutive `d = 0` tripling blocks (`n → ⋯ → 3 n → ⋯ → 3^j n`), then the rounding errors scale
   by exact powers of `3`, forcing `|e(n)| < 1 / (2 · 3^(j - 1))`. Since `e(n) ≠ 0`, no orbit stays
   in the `3n` channel forever.
3. **Elementary descent classes (Proposition 3):** For every odd `n ≥ 3`:
   * if `T n` is even, then `T^[2] n < n`;
   * if `T n` is odd and `4 ∣ T^[2] n`, then `T^[4] n < n`.
-/

@[expose] public section

namespace CubeRoot6Map

/-! ## Section 1: Theorem 2, Part 1 — Three-Odd-Step Identity -/

theorem beta_error_sum_lt : (beta ^ 2 + beta + 1) / 2 < 223 / 72 := by
  have hb0 := beta_pos
  have hb := beta_lt_eleven_sixths
  have hb2 : beta ^ 2 < (11 / 6 : ℝ) ^ 2 := by nlinarith
  linarith

/-- Exact algebraic identity for three consecutive odd steps:
`T^[3] n - 6 n = β^2 e(n) + β e(T n) + e(T^[2] n)`. -/
theorem three_odd_steps_error_eq (n : ℕ) :
    ((T^[3] n : ℤ) - 6 * (n : ℤ) : ℝ) =
      beta ^ 2 * err n + beta * err (T n) + err (T^[2] n) := by
  have h1 : (T n : ℝ) = beta * (n : ℝ) + err n := T_odd_eq_beta_mul_add_err n
  have h2 : (T (T n) : ℝ) = beta * (T n : ℝ) + err (T n) := T_odd_eq_beta_mul_add_err (T n)
  have h3 : (T (T (T n)) : ℝ) = beta * (T (T n) : ℝ) + err (T (T n)) :=
    T_odd_eq_beta_mul_add_err (T (T n))
  have ht2 : T^[2] n = T (T n) := rfl
  have ht3 : T^[3] n = T (T (T n)) := rfl
  rw [ht2, ht3]
  have hc := beta_cube
  push_cast
  calc
    (T (T (T n)) : ℝ) - 6 * (n : ℝ)
        = beta * (beta * (beta * (n : ℝ) + err n) + err (T n)) + err (T (T n)) - 6 * (n : ℝ) := by
          rw [h3, h2, h1]
    _ = (beta ^ 3 - 6) * (n : ℝ) + (beta ^ 2 * err n + beta * err (T n) + err (T (T n))) := by
          ring
    _ = beta ^ 2 * err n + beta * err (T n) + err (T (T n)) := by
          rw [hc]; ring

/-- Analytic upper bound `|T^[3] n - 6 n| < (β^2 + β + 1) / 2` for three consecutive odd steps. -/
theorem abs_three_odd_offset_lt_beta_bound {n : ℕ} (hn : 1 ≤ n)
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T^[2] n)) :
    |((T^[3] n : ℤ) - 6 * (n : ℤ) : ℝ)| < (beta ^ 2 + beta + 1) / 2 := by
  rw [three_odd_steps_error_eq n]
  have hb := beta_pos
  have he0 : |err n| < 1 / 2 := abs_err_lt_half h0 hn
  have he1 : |err (T n)| < 1 / 2 := abs_err_lt_half h1 (T_pos hn)
  have he2 : |err (T^[2] n)| < 1 / 2 := abs_err_lt_half h2 (T_iterate_pos hn 2)
  have htri1 :
      |beta ^ 2 * err n + beta * err (T n) + err (T^[2] n)| ≤
        |beta ^ 2 * err n + beta * err (T n)| + |err (T^[2] n)| := abs_add_le _ _
  have htri2 :
      |beta ^ 2 * err n + beta * err (T n)| ≤
        |beta ^ 2 * err n| + |beta * err (T n)| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hb), abs_of_pos hb] at htri2
  nlinarith

/-- **Theorem 2 (Part 1 — Three-odd-step offset bound):**
Whenever `n`, `T n`, and `T^[2] n` are odd (`n ≥ 1`), `|T^[3] n - 6 n| ≤ 3`. -/
theorem three_odd_steps_offset_abs_le_three {n : ℕ} (hn : 1 ≤ n)
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T^[2] n)) :
    |(T^[3] n : ℤ) - 6 * (n : ℤ)| ≤ 3 := by
  have hlt : |((T^[3] n : ℤ) - 6 * (n : ℤ) : ℝ)| < 4 := by
    linarith [abs_three_odd_offset_lt_beta_bound hn h0 h1 h2, beta_error_sum_lt]
  have hint : |((T^[3] n : ℤ) - 6 * (n : ℤ))| < 4 := by
    exact_mod_cast hlt
  omega

/-- **Theorem 2 (Part 1 — Membership form):**
Whenever `n`, `T n`, and `T^[2] n` are odd (`n ≥ 1`), `T^[3] n = 6 n + d` with
`d ∈ {-3, -2, -1, 0, 1, 2, 3}` and `d = β^2 e(n) + β e(T n) + e(T^[2] n)`. -/
theorem three_odd_steps_offset_mem {n : ℕ} (hn : 1 ≤ n)
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T^[2] n)) :
    ∃ d : ℤ, d ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) ∧
      (T^[3] n : ℤ) = 6 * (n : ℤ) + d ∧
      (d : ℝ) = beta ^ 2 * err n + beta * err (T n) + err (T^[2] n) := by
  refine ⟨(T^[3] n : ℤ) - 6 * (n : ℤ), ?_, by ring, by simpa using three_odd_steps_error_eq n⟩
  have hle := three_odd_steps_offset_abs_le_three hn h0 h1 h2
  have hbounds : -3 ≤ (T^[3] n : ℤ) - 6 * (n : ℤ) ∧ (T^[3] n : ℤ) - 6 * (n : ℤ) ≤ 3 :=
    abs_le.mp hle
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- When `d = 0` (`T^[3] n = 6 n`) for an odd `n`, `T^[3] n` is even and `T^[4] n = 3 n` is odd. -/
theorem three_odd_steps_d_zero {n : ℕ} (h0 : Odd n) (hd0 : T^[3] n = 6 * n) :
    Even (T^[3] n) ∧ T^[4] n = 3 * n ∧ Odd (T^[4] n) := by
  have hev : Even (T^[3] n) := ⟨3 * n, by omega⟩
  have ht4 : T^[4] n = 3 * n := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', hd0,
      show 6 * n = 2 * (3 * n) by omega, T_two_mul]
  have hodd4 : Odd (T^[4] n) := by
    rw [ht4]
    rcases h0 with ⟨k, rfl⟩
    exact ⟨3 * k + 1, by omega⟩
  exact ⟨hev, ht4, hodd4⟩

/-- For three consecutive odd steps, `T^[3] n` is odd if and only if the offset
`d = T^[3] n - 6 n` is odd. -/
theorem three_odd_steps_odd_iff_offset_odd (n : ℕ) :
    Odd (T^[3] n) ↔ Odd ((T^[3] n : ℤ) - 6 * (n : ℤ)) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ) - 3 * (n : ℤ), by omega⟩
  · rintro ⟨k, hk⟩
    have hnonneg : 0 ≤ k + 3 * (n : ℤ) := by omega
    refine ⟨(k + 3 * (n : ℤ)).toNat, ?_⟩
    omega

/-- For `n ≥ 1` with `T^[2] n` odd, the offset `d = T^[3] n - 6 n` equals
`round (β^2 e(n) + β e(T n))`. -/
theorem three_odd_steps_offset_eq_round {n : ℕ} (hn : 1 ≤ n)
    (h2 : Odd (T^[2] n)) :
    (T^[3] n : ℤ) - 6 * (n : ℤ) = round (beta ^ 2 * err n + beta * err (T n)) := by
  have hid := three_odd_steps_error_eq n
  have he2 : |err (T^[2] n)| < 1 / 2 := abs_err_lt_half h2 (T_iterate_pos hn 2)
  rw [abs_lt] at he2
  symm
  rw [round_eq, Int.floor_eq_iff]
  push_cast at hid ⊢
  constructor <;> linarith

/-! ## Section 2: Theorem 2, Part 2 — Closure of the `3n` Channel -/

/-- A single `d = 0` tripling block starting at `m`: `m`, `T m`, `T^[2] m` are all odd and
`T^[3] m = 6 * m` (so `T^[4] m = 3 * m`). -/
def IsTriplingBlock (m : ℕ) : Prop :=
  Odd m ∧ Odd (T m) ∧ Odd (T^[2] m) ∧ T^[3] m = 6 * m

theorem IsTriplingBlock.step4 {m : ℕ} (h : IsTriplingBlock m) : T^[4] m = 3 * m :=
  (three_odd_steps_d_zero h.1 h.2.2.2).2.1

/-- An orbit starting at `n` executes `j` consecutive `d = 0` tripling blocks
`n → ⋯ → 3 n → ⋯ → 3^j n`. -/
def ExecutesTriplingPasses (n j : ℕ) : Prop :=
  ∀ r : ℕ, r < j → IsTriplingBlock (3 ^ r * n)

theorem executesTriplingPasses_orbit {n j : ℕ} (h : ExecutesTriplingPasses n j) :
    ∀ r : ℕ, r ≤ j → T^[4 * r] n = 3 ^ r * n := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hblk := h r (by omega)
    calc
      T^[4 * (r + 1)] n = T^[4 + 4 * r] n := by ring_nf
      _ = T^[4] (T^[4 * r] n) := Function.iterate_add_apply T 4 (4 * r) n
      _ = T^[4] (3 ^ r * n) := by rw [hprev]
      _ = 3 * (3 ^ r * n) := hblk.step4
      _ = 3 ^ (r + 1) * n := by ring

theorem executesTriplingPasses_of_orbit {n j : ℕ}
    (h : ∀ r : ℕ, r < j → IsTriplingBlock (T^[4 * r] n)) :
    ExecutesTriplingPasses n j := by
  intro r hr
  have horb : ∀ k : ℕ, k ≤ j → T^[4 * k] n = 3 ^ k * n := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hblk := h k (by omega)
      rw [hprev] at hblk
      calc
        T^[4 * (k + 1)] n = T^[4 + 4 * k] n := by ring_nf
        _ = T^[4] (T^[4 * k] n) := Function.iterate_add_apply T 4 (4 * k) n
        _ = T^[4] (3 ^ k * n) := by rw [hprev]
        _ = 3 * (3 ^ k * n) := hblk.step4
        _ = 3 ^ (k + 1) * n := by ring
  have hr_eq := horb r (by omega)
  have hblk := h r hr
  rwa [hr_eq] at hblk

private theorem eq_of_odd_of_abs_sub_lt_two {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : |(a : ℝ) - (b : ℝ)| < 2) : a = b := by
  have hint : |((a : ℤ) - (b : ℤ))| < 2 := by exact_mod_cast h
  have hlt := abs_lt.mp hint
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨l, rfl⟩
  omega

/-- Exact `3^r`-scaling of iterates and rounding errors along `j` consecutive `d = 0` tripling
passes. -/
theorem tripling_passes_scaling {n j : ℕ} (hn : 1 ≤ n) (h : ExecutesTriplingPasses n j) :
    ∀ r : ℕ, r < j →
      T (3 ^ r * n) = 3 ^ r * T n ∧
      T^[2] (3 ^ r * n) = 3 ^ r * T^[2] n ∧
      err (3 ^ r * n) = (3 : ℝ) ^ r * err n ∧
      err (3 ^ r * T n) = (3 : ℝ) ^ r * err (T n) ∧
      err (3 ^ r * T^[2] n) = (3 : ℝ) ^ r * err (T^[2] n) := by
  intro r hr
  induction r with
  | zero =>
    simp
  | succ r ih =>
    obtain ⟨hT1, hT2, he0, he1, he2⟩ := ih (by omega)
    have hblk0 := h 0 (by omega)
    simp only [pow_zero, one_mul] at hblk0
    have hblkr := h r (by omega)
    have hblk := h (r + 1) hr
    have hpos_r : 1 ≤ 3 ^ r * n := Nat.mul_pos (pow_pos (by norm_num) r) hn
    have hpos_r1 : 1 ≤ 3 ^ (r + 1) * n := Nat.mul_pos (pow_pos (by norm_num) (r + 1)) hn
    have h3odd : Odd (3 ^ (r + 1)) := Odd.pow ⟨1, rfl⟩
    -- Step 1: T (3^(r+1) * n) = 3^(r+1) * T n
    have he0_r : |err (3 ^ r * n)| < 1 / 2 := abs_err_lt_half hblkr.1 hpos_r
    have he0_r1 : |err (3 ^ (r + 1) * n)| < 1 / 2 := abs_err_lt_half hblk.1 hpos_r1
    have hdiff1 : |((T (3 ^ (r + 1) * n) : ℕ) : ℝ) - ((3 ^ (r + 1) * T n : ℕ) : ℝ)| < 2 := by
      have hid :
          ((T (3 ^ (r + 1) * n) : ℕ) : ℝ) - ((3 ^ (r + 1) * T n : ℕ) : ℝ) =
            err (3 ^ (r + 1) * n) - 3 * err (3 ^ r * n) := by
        rw [he0]
        unfold err
        push_cast
        ring
      rw [hid]
      have htri : |err (3 ^ (r + 1) * n) - 3 * err (3 ^ r * n)| ≤
          |err (3 ^ (r + 1) * n)| + |3 * err (3 ^ r * n)| := abs_sub _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
      linarith
    have hT1_next : T (3 ^ (r + 1) * n) = 3 ^ (r + 1) * T n :=
      eq_of_odd_of_abs_sub_lt_two hblk.2.1 (h3odd.mul hblk0.2.1) hdiff1
    have he0_next : err (3 ^ (r + 1) * n) = (3 : ℝ) ^ (r + 1) * err n := by
      unfold err
      rw [hT1_next]
      push_cast
      ring
    -- Step 2: T^[2] (3^(r+1) * n) = 3^(r+1) * T^[2] n
    have hpos_T1r : 1 ≤ 3 ^ r * T n := Nat.mul_pos (pow_pos (by norm_num) r) (T_pos hn)
    have hpos_T1r1 : 1 ≤ 3 ^ (r + 1) * T n := Nat.mul_pos (pow_pos (by norm_num) (r + 1)) (T_pos hn)
    have hodd_T1r : Odd (3 ^ r * T n) := by rw [← hT1]; exact hblkr.2.1
    have hodd_T1r1 : Odd (3 ^ (r + 1) * T n) := by rw [← hT1_next]; exact hblk.2.1
    have he1_r : |err (3 ^ r * T n)| < 1 / 2 := abs_err_lt_half hodd_T1r hpos_T1r
    have he1_r1 : |err (3 ^ (r + 1) * T n)| < 1 / 2 := abs_err_lt_half hodd_T1r1 hpos_T1r1
    have ht2_eq : T^[2] (3 ^ (r + 1) * n) = T (3 ^ (r + 1) * T n) := by
      change T (T (3 ^ (r + 1) * n)) = _
      rw [hT1_next]
    have hdiff2 :
        |((T (3 ^ (r + 1) * T n) : ℕ) : ℝ) - ((3 ^ (r + 1) * T^[2] n : ℕ) : ℝ)| < 2 := by
      have hid :
          ((T (3 ^ (r + 1) * T n) : ℕ) : ℝ) - ((3 ^ (r + 1) * T^[2] n : ℕ) : ℝ) =
            err (3 ^ (r + 1) * T n) - 3 * err (3 ^ r * T n) := by
        rw [he1]
        unfold err
        have ht2n : T^[2] n = T (T n) := rfl
        rw [ht2n]
        push_cast
        ring
      rw [hid]
      have htri : |err (3 ^ (r + 1) * T n) - 3 * err (3 ^ r * T n)| ≤
          |err (3 ^ (r + 1) * T n)| + |3 * err (3 ^ r * T n)| := abs_sub _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
      linarith
    have hT2_next : T^[2] (3 ^ (r + 1) * n) = 3 ^ (r + 1) * T^[2] n := by
      rw [ht2_eq]
      exact eq_of_odd_of_abs_sub_lt_two (by rw [← ht2_eq]; exact hblk.2.2.1)
        (h3odd.mul hblk0.2.2.1) hdiff2
    have he1_next : err (3 ^ (r + 1) * T n) = (3 : ℝ) ^ (r + 1) * err (T n) := by
      unfold err
      have hT_eq : T (3 ^ (r + 1) * T n) = 3 ^ (r + 1) * T^[2] n := by rw [← ht2_eq, hT2_next]
      rw [hT_eq]
      change ((3 ^ (r + 1) * T (T n) : ℕ) : ℝ) - _ = _
      push_cast
      ring
    -- Step 3: err (3^(r+1) * T^[2] n) = 3^(r+1) * err (T^[2] n)
    have he2_next : err (3 ^ (r + 1) * T^[2] n) = (3 : ℝ) ^ (r + 1) * err (T^[2] n) := by
      unfold err
      have hT3 : T (3 ^ (r + 1) * T^[2] n) = 6 * (3 ^ (r + 1) * n) := by
        rw [← hT2_next]
        exact hblk.2.2.2
      have hT30 : T (T^[2] n) = 6 * n := hblk0.2.2.2
      rw [hT3, hT30]
      push_cast
      ring
    exact ⟨hT1_next, hT2_next, he0_next, he1_next, he2_next⟩

/-- **Theorem 2 (Part 2 — Quantitative Error Bound):**
Executing `j ≥ 1` consecutive `d = 0` tripling passes from `n ≥ 1` requires
`|e(n)| < 1 / (2 · 3^(j - 1))`. -/
theorem tripling_passes_error_bound {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (h : ExecutesTriplingPasses n j) :
    |err n| < 1 / (2 * (3 : ℝ) ^ (j - 1)) := by
  have hlt : j - 1 < j := by omega
  have ⟨_, _, he0, _, _⟩ := tripling_passes_scaling hn h (j - 1) hlt
  have hblk := h (j - 1) hlt
  have hpos : 1 ≤ 3 ^ (j - 1) * n := Nat.mul_pos (pow_pos (by norm_num) (j - 1)) hn
  have habs : |err (3 ^ (j - 1) * n)| < 1 / 2 := abs_err_lt_half hblk.1 hpos
  rw [he0, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 3) (j - 1))] at habs
  have h3pos : (0 : ℝ) < 2 * (3 : ℝ) ^ (j - 1) := by positivity
  rw [lt_div_iff₀ h3pos]
  linarith

/-- Explicit upper bound on the number of consecutive `3n`-channel passes:
`3^(j - 1) < 1 / (2 |e(n)|)`. -/
theorem tripling_passes_length_bound {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (h : ExecutesTriplingPasses n j) :
    (3 : ℝ) ^ (j - 1) < 1 / (2 * |err n|) := by
  have hbound := tripling_passes_error_bound hn hj h
  have hne : |err n| > 0 := abs_pos.mpr (err_ne_zero hn)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (j - 1) := by positivity
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * |err n|)]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (3 : ℝ) ^ (j - 1))] at hbound
  linarith

/-- **Theorem 2 (Part 2 — Closure of the `3n` Channel):**
No positive integer orbit remains in the `d = 0` (`3n`) channel indefinitely. -/
theorem no_infinite_3n_channel {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ j : ℕ, ExecutesTriplingPasses n j := by
  intro hall
  have hpos : 0 < 1 / (2 * |err n|) := by
    have := abs_pos.mpr (err_ne_zero hn)
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * |err n|))
  have hlt := tripling_passes_length_bound hn (by omega : 1 ≤ k + 1) (hall (k + 1))
  simp only [Nat.add_sub_cancel] at hlt
  have hpow : (k : ℝ) < (3 : ℝ) ^ k := by
    have hnat : k < 3 ^ k := Nat.lt_pow_self (by norm_num : 1 < 3)
    exact_mod_cast hnat
  linarith

/-! ## Section 3: Proposition 3 — Elementary Descent Classes -/

/-- **Proposition 3 (Part 1):** For every odd `n ≥ 3`, if `T n` is even, then `T^[2] n < n`. -/
theorem easy_descent_two_steps {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (heven : Even (T n)) :
    T^[2] n < n := by
  have hn1 : 1 ≤ n := by omega
  have hT_lt : (T n : ℝ) < beta * (n : ℝ) + 1 / 2 := T_odd_lt_beta_mul_add_half hodd hn1
  have hbeta := beta_lt_eleven_sixths
  have ht2 : T^[2] n = T n / 2 := by
    change T (T n) = T n / 2
    exact T_even heven
  have hmul : 2 * T^[2] n = T n := by
    rw [ht2]
    rcases heven with ⟨k, hk⟩
    omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hreal : (T^[2] n : ℝ) < (n : ℝ) := by
    have hcast : (2 : ℝ) * (T^[2] n : ℝ) = (T n : ℝ) := by exact_mod_cast hmul
    nlinarith
  exact_mod_cast hreal

/-- **Proposition 3 (Part 2):** For every odd `n ≥ 3`, if `T n` is odd and `4 ∣ T^[2] n`, then
`T^[4] n < n`. -/
theorem easy_descent_four_steps {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hodd1 : Odd (T n)) (hdvd4 : 4 ∣ T^[2] n) :
    T^[4] n < n := by
  have hn1 : 1 ≤ n := by omega
  have hT1_lt : (T n : ℝ) < beta * (n : ℝ) + 1 / 2 := T_odd_lt_beta_mul_add_half hodd hn1
  have hT2_lt : (T^[2] n : ℝ) < beta * (T n : ℝ) + 1 / 2 := by
    change (T (T n) : ℝ) < _
    exact T_odd_lt_beta_mul_add_half hodd1 (T_pos hn1)
  rcases hdvd4 with ⟨q, hq⟩
  have ht3 : T^[3] n = 2 * q := by
    change T (T^[2] n) = 2 * q
    rw [hq, show 4 * q = 2 * (2 * q) by omega, T_two_mul]
  have ht4 : T^[4] n = q := by
    change T (T^[3] n) = q
    rw [ht3, T_two_mul]
  have hmul4 : 4 * T^[4] n = T^[2] n := by rw [ht4, hq]
  have hb0 := beta_pos
  have hb := beta_lt_eleven_sixths
  have hT2_bound : (T^[2] n : ℝ) < beta ^ 2 * (n : ℝ) + (beta + 1) / 2 := by nlinarith
  have hb2 : beta ^ 2 < (11 / 6 : ℝ) ^ 2 := by nlinarith
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : (4 : ℝ) * (T^[4] n : ℝ) = (T^[2] n : ℝ) := by exact_mod_cast hmul4
  have hreal : (T^[4] n : ℝ) < (n : ℝ) := by nlinarith
  exact_mod_cast hreal

end CubeRoot6Map
