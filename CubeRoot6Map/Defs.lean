/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.Int.Basic

public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Core Definitions and Exact Integer Cube Criterion for `CubeRoot6Map`

Formalizes the cube-root-of-6 map (`cube-root-of-6-map`):

* `T n = n / 2` for even `n`,
* `T n = round (n * 6^(1/3))` for odd `n`, defined in exact integer arithmetic via
  `T n = (icbrt (48 * n ^ 3) + 1) / 2` with natural-number division.

This module proves:
1. Total pure-kernel integer cube root `icbrt` and its exact specification
   `(icbrt x)^3 ≤ x < (icbrt x + 1)^3`.
2. Algebraic properties of `β = 6^(1/3)`: `β^3 = 6`, `1 < β < 11/6 < 2`,
   `ℚ`-linear independence of `1, β, β^2` (by 2-adic descent on the norm form
   `a^3 + 6 b^3 + 36 c^3 - 18 a b c = 0`), irrationality of `β`, and `48 n^3` never a cube for `n ≥ 1`.
3. **Proposition 1 (Exact Integer Cube Criterion):** for every odd `n ≥ 1`, `n * β` is never a
   half-integer, and for every `m ≥ 1`,
   `T n = m ↔ (2 * m - 1)^3 < 48 * n^3 ∧ 48 * n^3 < (2 * m + 1)^3 ↔ |(m : ℝ) - n * β| < 1/2`,
   equivalently `(T n : ℤ) = round (n * β)`.
4. Signed error `err n = T n - β * n`, nonzero for `n ≥ 1` and satisfying `|err n| < 1/2` for odd
   `n ≥ 1`.
5. The definition of `CubeRoot6Conjecture`, the variants `T_floor` and `T_ceil`, and the
   strong-induction stopping-time criterion `reaches_one_of_stopping_sweep`.
   `CycleBound.lean` proves the equivalence with absence of nontrivial cycles and
   boundedness of every positive orbit.
-/

@[expose] public section

namespace CubeRoot6Map

/-! ## Section 1: Pure-Kernel Integer Cube Root -/

/-- Well-founded binary search for `⌊x^(1/3)⌋` on `[lo, hi)` maintaining `lo^3 ≤ x < hi^3`. -/
def icbrtSearch (x lo hi : ℕ) : ℕ :=
  if _ : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if mid * mid * mid ≤ x then
      icbrtSearch x mid hi
    else
      icbrtSearch x lo mid
  else
    lo
termination_by hi - lo

/-- Exact integer cube root `⌊x^(1/3)⌋` for `x : ℕ`. -/
def icbrt (x : ℕ) : ℕ :=
  icbrtSearch x 0 (x + 1)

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

private theorem lt_succ_cube (x : ℕ) : x < (x + 1) ^ 3 := by
  have h : (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 := by ring
  omega

theorem icbrt_le (x : ℕ) : (icbrt x) ^ 3 ≤ x := by
  have h0 : 0 ^ 3 ≤ x := by simp
  exact (icbrtSearch_spec x 0 (x + 1) h0 (lt_succ_cube x) (Nat.succ_pos x)).1

theorem lt_succ_icbrt (x : ℕ) : x < (icbrt x + 1) ^ 3 := by
  have h0 : 0 ^ 3 ≤ x := by simp
  exact (icbrtSearch_spec x 0 (x + 1) h0 (lt_succ_cube x) (Nat.succ_pos x)).2

theorem icbrt_eq_iff (x q : ℕ) :
    icbrt x = q ↔ q ^ 3 ≤ x ∧ x < (q + 1) ^ 3 := by
  constructor
  · rintro rfl
    exact ⟨icbrt_le x, lt_succ_icbrt x⟩
  · rintro ⟨hq1, hq2⟩
    have h1 := icbrt_le x
    have h2 := lt_succ_icbrt x
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : icbrt x + 1 ≤ q := hlt
      have hpow : (icbrt x + 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hle 3
      omega
    · have hle : q + 1 ≤ icbrt x := hgt
      have hpow : (q + 1) ^ 3 ≤ (icbrt x) ^ 3 := Nat.pow_le_pow_left hle 3
      omega

/-! ## Section 2: Map Definitions and Siblings -/

/-- Exact odd step of the cube-root-of-6 map: `m = ⌊(⌊(48 n^3)^(1/3)⌋ + 1) / 2⌋`. -/
def oddStep (n : ℕ) : ℕ :=
  (icbrt (48 * n ^ 3) + 1) / 2

/-- On natural numbers, `T` halves even inputs and rounds `n * 6^(1/3)` to the nearest integer for odd inputs. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else oddStep n

/-- Floor sibling `n ↦ ⌊n * 6^(1/3)⌋` on odd natural numbers (used in negative-mutation controls). -/
def T_floor (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else icbrt (6 * n ^ 3)

/-- Ceiling sibling `n ↦ ⌈n * 6^(1/3)⌉` on odd natural numbers (used in negative-mutation controls). -/
def T_ceil (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else icbrt (6 * n ^ 3) + 1

theorem T_even {n : ℕ} (hn : Even n) : T n = n / 2 := by
  unfold T
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  simp [hmod]

theorem T_odd {n : ℕ} (hn : Odd n) : T n = oddStep n := by
  unfold T
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  simp [hmod]

theorem T_two_mul (k : ℕ) : T (2 * k) = k := by
  rw [T_even ⟨k, by omega⟩]
  omega

theorem T_one : T 1 = 2 := by
  rw [T_odd ⟨0, by omega⟩, oddStep]
  have hc : icbrt (48 * 1 ^ 3) = 3 := by
    rw [icbrt_eq_iff]
    norm_num
  rw [hc]

theorem T_two : T 2 = 1 := by
  exact T_two_mul 1

/-! ## Section 3: The Real Multiplier `β = 6^(1/3)` and `ℚ`-Linear Independence -/

/-- The cube root of 6: `β = 6^(1/3) ≈ 1.8171205928...`. -/
noncomputable def beta : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3)

theorem beta_pos : 0 < beta := by
  unfold beta
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem beta_nonneg : 0 ≤ beta := beta_pos.le

theorem beta_cube : beta ^ 3 = 6 := by
  unfold beta
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

theorem one_lt_beta : 1 < beta := by
  have hb := beta_pos
  have hc := beta_cube
  nlinarith [sq_nonneg (beta - 1)]

theorem beta_lt_eleven_sixths : beta < 11 / 6 := by
  have hb := beta_pos
  have hc := beta_cube
  by_contra h
  push Not at h
  have h3 : (11 / 6 : ℝ) ^ 3 ≤ beta ^ 3 := by
    gcongr
  rw [hc] at h3
  norm_num at h3

theorem beta_lt_two : beta < 2 := by
  linarith [beta_lt_eleven_sixths]

private theorem norm_form_eq_zero_imp :
    ∀ a b c : ℤ, a ^ 3 + 6 * b ^ 3 + 36 * c ^ 3 - 18 * a * b * c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c
  induction hn : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on
      generalizing a b c with
  | h s ih =>
    intro h0
    by_cases hs : s = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      exact ⟨ha, hb, hc⟩
    · have ha_even : 2 ∣ a := by
        have h2 : 2 ∣ a ^ 3 := ⟨-(3 * b ^ 3 + 18 * c ^ 3 - 9 * a * b * c), by linarith⟩
        exact Int.Prime.dvd_pow' Nat.prime_two h2
      rcases ha_even with ⟨a', rfl⟩
      have h1 : 4 * a' ^ 3 + 3 * b ^ 3 + 18 * c ^ 3 - 18 * a' * b * c = 0 := by linarith
      have hb_even : 2 ∣ b := by
        have h2 : 2 ∣ b ^ 3 := ⟨-(2 * a' ^ 3 + b ^ 3 + 9 * c ^ 3 - 9 * a' * b * c), by linarith⟩
        exact Int.Prime.dvd_pow' Nat.prime_two h2
      rcases hb_even with ⟨b', rfl⟩
      have h2 : 2 * a' ^ 3 + 12 * b' ^ 3 + 9 * c ^ 3 - 18 * a' * b' * c = 0 := by linarith
      have hc_even : 2 ∣ c := by
        have h3 : 2 ∣ c ^ 3 := ⟨-(a' ^ 3 + 6 * b' ^ 3 + 4 * c ^ 3 - 9 * a' * b' * c), by linarith⟩
        exact Int.Prime.dvd_pow' Nat.prime_two h3
      rcases hc_even with ⟨c', rfl⟩
      have h3 : a' ^ 3 + 6 * b' ^ 3 + 36 * c' ^ 3 - 18 * a' * b' * c' = 0 := by linarith
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs < s := by
        have ha' : (2 * a').natAbs = 2 * a'.natAbs := by omega
        have hb' : (2 * b').natAbs = 2 * b'.natAbs := by omega
        have hc' : (2 * c').natAbs = 2 * c'.natAbs := by omega
        omega
      obtain ⟨rfl, rfl, rfl⟩ := ih _ hlt a' b' c' rfl h3
      exact ⟨rfl, rfl, rfl⟩

/-- `1, β, β^2` are linearly independent over `ℤ` (hence over `ℚ`), matching the irreducibility of
`x^3 - 6`. -/
theorem linIndep_one_beta_betaSq (a b c : ℤ)
    (h : (a : ℝ) + (b : ℝ) * beta + (c : ℝ) * beta ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc := beta_cube
  have hnorm_real : ((a ^ 3 + 6 * b ^ 3 + 36 * c ^ 3 - 18 * a * b * c : ℤ) : ℝ) = 0 := by
    push_cast
    have hid :
        ((a : ℝ) + (b : ℝ) * beta + (c : ℝ) * beta ^ 2) *
          ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 * beta ^ 2 + (c : ℝ) ^ 2 * beta ^ 4 -
            (a : ℝ) * (b : ℝ) * beta - (b : ℝ) * (c : ℝ) * beta ^ 3 -
            (c : ℝ) * (a : ℝ) * beta ^ 2) =
        (a : ℝ) ^ 3 + (b : ℝ) ^ 3 * beta ^ 3 + (c : ℝ) ^ 3 * (beta ^ 3) ^ 2 -
          3 * (a : ℝ) * (b : ℝ) * (c : ℝ) * beta ^ 3 := by
      ring
    rw [h, zero_mul, hc] at hid
    linarith
  have hnorm_int : a ^ 3 + 6 * b ^ 3 + 36 * c ^ 3 - 18 * a * b * c = 0 := by
    exact_mod_cast hnorm_real
  exact norm_form_eq_zero_imp a b c hnorm_int

theorem irrational_beta : Irrational beta := by
  rw [irrational_iff_ne_rational]
  intro a b hb heq
  have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hmul : beta * (b : ℝ) = (a : ℝ) := by
    have := congrArg (· * (b : ℝ)) heq
    simpa [div_mul_cancel₀ _ hb'] using this
  have hlin : ((-a : ℤ) : ℝ) + (b : ℝ) * beta + ((0 : ℤ) : ℝ) * beta ^ 2 = 0 := by
    push_cast
    linarith
  have ⟨_, hb0, _⟩ := linIndep_one_beta_betaSq (-a) b 0 hlin
  exact hb hb0

theorem fortyEight_mul_cube_ne_cube (n q : ℕ) (hn : 1 ≤ n) :
    q ^ 3 ≠ 48 * n ^ 3 := by
  intro heq
  have hbpos := beta_pos
  have hreal : (q : ℝ) = 2 * (n : ℝ) * beta := by
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hr0 : (0 : ℝ) ≤ 2 * (n : ℝ) * beta := by positivity
    have hcube : (q : ℝ) ^ 3 = (2 * (n : ℝ) * beta) ^ 3 := by
      calc
        (q : ℝ) ^ 3 = ((q ^ 3 : ℕ) : ℝ) := by push_cast; ring
        _ = ((48 * n ^ 3 : ℕ) : ℝ) := by rw [heq]
        _ = 8 * (n : ℝ) ^ 3 * 6 := by push_cast; ring
        _ = 8 * (n : ℝ) ^ 3 * beta ^ 3 := by rw [beta_cube]
        _ = (2 * (n : ℝ) * beta) ^ 3 := by ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q : ℝ) ^ 3 < (2 * (n : ℝ) * beta) ^ 3 := by gcongr
      linarith
    · have : (2 * (n : ℝ) * beta) ^ 3 < (q : ℝ) ^ 3 := by gcongr
      linarith
  have hlin : ((-(q : ℤ) : ℤ) : ℝ) + ((2 * n : ℕ) : ℤ) * beta + ((0 : ℤ) : ℝ) * beta ^ 2 = 0 := by
    push_cast
    linarith
  have ⟨_, hn0, _⟩ := linIndep_one_beta_betaSq (-(q : ℤ)) ((2 * n : ℕ) : ℤ) 0 hlin
  omega

theorem fortyEight_mul_cube_ne_odd_cube (n : ℕ) (k : ℤ) :
    ((48 * n ^ 3 : ℕ) : ℤ) ≠ (2 * k + 1) ^ 3 := by
  intro heq
  have h1 : (2 * k + 1) ^ 3 % 2 = 1 := by
    have : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
    omega
  have h2 : ((48 * n ^ 3 : ℕ) : ℤ) % 2 = 0 := by
    push_cast
    omega
  omega

/-! ## Section 4: Proposition 1 (Exact Integer Cube Criterion) -/

/-- **Proposition 1 (Part 1):** For every positive integer `n`, `n * 6^(1/3)` is never a half-integer,
so its nearest integer is uniquely defined. -/
theorem mul_beta_ne_half_int (n : ℕ) (k : ℤ) :
    (n : ℝ) * beta ≠ (k : ℝ) + 1 / 2 := by
  intro h
  have h2 : (2 * (n : ℝ) * beta) ^ 3 = ((2 * k + 1 : ℤ) : ℝ) ^ 3 := by
    have : 2 * (n : ℝ) * beta = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [this]
  have hlhs : (2 * (n : ℝ) * beta) ^ 3 = (((48 * n ^ 3 : ℕ) : ℤ) : ℝ) := by
    calc
      (2 * (n : ℝ) * beta) ^ 3 = 8 * (n : ℝ) ^ 3 * beta ^ 3 := by ring
      _ = 8 * (n : ℝ) ^ 3 * 6 := by rw [beta_cube]
      _ = (((48 * n ^ 3 : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [hlhs] at h2
  have hint : ((48 * n ^ 3 : ℕ) : ℤ) = (2 * k + 1) ^ 3 := by exact_mod_cast h2
  exact fortyEight_mul_cube_ne_odd_cube n k hint

/-- Exact integer cube bracket for `oddStep`:
`oddStep n = m ↔ (2m - 1)^3 < 48 n^3 < (2m + 1)^3` for every `n ≥ 1` and `m ≥ 1`. -/
theorem oddStep_eq_iff_cube {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    oddStep n = m ↔ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3 := by
  set q := icbrt (48 * n ^ 3)
  have hq_le : q ^ 3 ≤ 48 * n ^ 3 := icbrt_le (48 * n ^ 3)
  have hq_ne : q ^ 3 ≠ 48 * n ^ 3 := fortyEight_mul_cube_ne_cube n q hn
  have hq_lt : q ^ 3 < 48 * n ^ 3 := lt_of_le_of_ne hq_le hq_ne
  have hq_succ : 48 * n ^ 3 < (q + 1) ^ 3 := lt_succ_icbrt (48 * n ^ 3)
  unfold oddStep
  change (q + 1) / 2 = m ↔ _
  constructor
  · intro hqm
    have hq_cases : q = 2 * m - 1 ∨ q = 2 * m := by omega
    rcases hq_cases with hqeq | hqeq
    · constructor
      · rw [← hqeq]; exact hq_lt
      · have hle : q + 1 ≤ 2 * m + 1 := by omega
        exact lt_of_lt_of_le hq_succ (Nat.pow_le_pow_left hle 3)
    · constructor
      · have hle : 2 * m - 1 ≤ q := by omega
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 3) hq_lt
      · rw [← hqeq]; exact hq_succ
  · rintro ⟨h1, h2⟩
    have hlow : 2 * m - 1 ≤ q := by
      by_contra hlt
      push Not at hlt
      have hle : q + 1 ≤ 2 * m - 1 := hlt
      have hpow : (q + 1) ^ 3 ≤ (2 * m - 1) ^ 3 := Nat.pow_le_pow_left hle 3
      omega
    have hhigh : q < 2 * m + 1 := by
      by_contra hge
      push Not at hge
      have hpow : (2 * m + 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    omega

theorem oddStep_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ oddStep n := by
  unfold oddStep
  have h48 : 3 ^ 3 ≤ 48 * n ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    omega
  have hq : 3 ≤ icbrt (48 * n ^ 3) := by
    by_contra hlt
    push Not at hlt
    have hle : icbrt (48 * n ^ 3) + 1 ≤ 3 := hlt
    have hpow : (icbrt (48 * n ^ 3) + 1) ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hle 3
    have hsucc := lt_succ_icbrt (48 * n ^ 3)
    omega
  omega

theorem oddStep_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ oddStep n := by
  have := oddStep_ge_two hn
  omega

/-- **Proposition 1 (Part 2 — Exact Integer Cube Criterion):**
For every odd `n ≥ 1` and `m ≥ 1`,
`T n = m ↔ (2 m - 1)^3 < 48 n^3 ∧ 48 n^3 < (2 m + 1)^3`. -/
theorem T_odd_eq_iff_cube {n m : ℕ} (hodd : Odd n) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    T n = m ↔ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3 := by
  rw [T_odd hodd]
  exact oddStep_eq_iff_cube hn hm

/-- **Proposition 1 (Part 3 — Exact Real Nearest-Integer Equivalence):**
For every odd `n ≥ 1` and `m : ℕ`, `T n = m` if and only if `|(m : ℝ) - n * β| < 1 / 2`. -/
theorem T_odd_eq_iff_real {n m : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    T n = m ↔ |(m : ℝ) - (n : ℝ) * beta| < 1 / 2 := by
  by_cases hm : m = 0
  · subst hm
    constructor
    · intro h
      rw [T_odd hodd] at h
      have := oddStep_pos hn
      omega
    · intro h
      have hnb : 1 < (n : ℝ) * beta := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [one_lt_beta]
      rw [abs_lt] at h
      linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hbpos := beta_pos
    rw [T_odd_eq_iff_cube hodd hn hm1]
    have hlo_nonneg : (0 : ℝ) ≤ (2 * m - 1 : ℕ) := Nat.cast_nonneg _
    have hhi_nonneg : (0 : ℝ) ≤ (2 * m + 1 : ℕ) := Nat.cast_nonneg _
    have hmid_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) * beta := by positivity
    have hcast_lo : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have : 1 ≤ 2 * m := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    have hcast_hi : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      push_cast; ring
    have h48 : ((48 * n ^ 3 : ℕ) : ℝ) = (2 * (n : ℝ) * beta) ^ 3 := by
      calc
        ((48 * n ^ 3 : ℕ) : ℝ) = 8 * (n : ℝ) ^ 3 * 6 := by push_cast; ring
        _ = 8 * (n : ℝ) ^ 3 * beta ^ 3 := by rw [beta_cube]
        _ = (2 * (n : ℝ) * beta) ^ 3 := by ring
    constructor
    · rintro ⟨h1, h2⟩
      have h1r : ((2 * m - 1 : ℕ) : ℝ) ^ 3 < (2 * (n : ℝ) * beta) ^ 3 := by
        rw [← h48]; exact_mod_cast h1
      have h2r : (2 * (n : ℝ) * beta) ^ 3 < ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
        rw [← h48]; exact_mod_cast h2
      have ha : ((2 * m - 1 : ℕ) : ℝ) < 2 * (n : ℝ) * beta := by
        by_contra hge; push Not at hge
        have : (2 * (n : ℝ) * beta) ^ 3 ≤ ((2 * m - 1 : ℕ) : ℝ) ^ 3 := by gcongr
        linarith
      have hb : 2 * (n : ℝ) * beta < ((2 * m + 1 : ℕ) : ℝ) := by
        by_contra hge; push Not at hge
        have : ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * (n : ℝ) * beta) ^ 3 := by gcongr
        linarith
      rw [hcast_lo] at ha
      rw [hcast_hi] at hb
      rw [abs_lt]
      constructor <;> linarith
    · intro habs
      rw [abs_lt] at habs
      have ha : ((2 * m - 1 : ℕ) : ℝ) < 2 * (n : ℝ) * beta := by rw [hcast_lo]; linarith
      have hb : 2 * (n : ℝ) * beta < ((2 * m + 1 : ℕ) : ℝ) := by rw [hcast_hi]; linarith
      have h1r : ((2 * m - 1 : ℕ) : ℝ) ^ 3 < ((48 * n ^ 3 : ℕ) : ℝ) := by
        rw [h48]; gcongr
      have h2r : ((48 * n ^ 3 : ℕ) : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
        rw [h48]; gcongr
      exact ⟨by exact_mod_cast h1r, by exact_mod_cast h2r⟩

/-- **Proposition 1 (Part 4 — Equivalence with Mathlib `round`):**
For every odd `n ≥ 1`, `(T n : ℤ) = round ((n : ℝ) * beta)`. -/
theorem T_odd_eq_round {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    (T n : ℤ) = round ((n : ℝ) * beta) := by
  have habs : |((T n : ℕ) : ℝ) - (n : ℝ) * beta| < 1 / 2 :=
    (T_odd_eq_iff_real hodd hn).mp rfl
  rw [abs_lt] at habs
  symm
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [T_even hev]
    rcases hev with ⟨k, rfl⟩
    omega
  · rw [T_odd hodd]
    exact oddStep_pos hn

theorem T_iterate_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

/-! ## Section 5: Signed Rounding Error `err` -/

/-- Signed rounding error `e(n) = T(n) - β n` (meaningful for odd `n ≥ 1`). -/
noncomputable def err (n : ℕ) : ℝ :=
  (T n : ℝ) - beta * (n : ℝ)

theorem T_odd_eq_beta_mul_add_err (n : ℕ) :
    (T n : ℝ) = beta * (n : ℝ) + err n := by
  unfold err; ring

theorem abs_err_lt_half {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    |err n| < 1 / 2 := by
  have h := (T_odd_eq_iff_real hodd hn).mp rfl
  simpa [err, mul_comm] using h

theorem err_gt_neg_half {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    -(1 / 2 : ℝ) < err n :=
  (abs_lt.mp (abs_err_lt_half hodd hn)).1

theorem err_lt_half {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    err n < 1 / 2 :=
  (abs_lt.mp (abs_err_lt_half hodd hn)).2

theorem err_ne_zero {n : ℕ} (hn : 1 ≤ n) : err n ≠ 0 := by
  intro h
  unfold err at h
  have hlin : (((T n : ℕ) : ℤ) : ℝ) + ((-(n : ℤ) : ℤ) : ℝ) * beta + ((0 : ℤ) : ℝ) * beta ^ 2 = 0 := by
    push_cast; linarith
  have ⟨_, hn0, _⟩ := linIndep_one_beta_betaSq (T n : ℤ) (-(n : ℤ)) 0 hlin
  omega

theorem T_odd_lt_beta_mul_add_half {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    (T n : ℝ) < beta * (n : ℝ) + 1 / 2 := by
  linarith [T_odd_eq_beta_mul_add_err n, err_lt_half hodd hn]

theorem T_odd_gt_beta_mul_sub_half {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    beta * (n : ℝ) - 1 / 2 < (T n : ℝ) := by
  linarith [T_odd_eq_beta_mul_add_err n, err_gt_neg_half hodd hn]

theorem T_odd_gt_self {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) : n < T n := by
  have hgt := T_odd_gt_beta_mul_sub_half hodd hn
  have hbeta : (3 / 2 : ℝ) < beta := by
    have hb := beta_pos
    have hc := beta_cube
    by_contra hle; push Not at hle
    have : beta ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by gcongr
    rw [hc] at this
    norm_num at this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : (n : ℝ) < (T n : ℝ) := by nlinarith
  exact_mod_cast hlt

/-! ## Section 6: The Open Conjecture and Strong-Induction Stopping-Time Criterion -/

/-- Predicate expressing that the orbit of `n` eventually reaches `1`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- **Conjecture 8 (Main Convergence Conjecture, UNSETTLED):**
Every positive integer `n ≥ 1` eventually reaches `1` (hence enters `1 → 2 → 1`).
Stated faithfully; NOT claimed proved. -/
def CubeRoot6Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesOne n

theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩

theorem reachesOne_two : ReachesOne 2 := ⟨1, T_two⟩

theorem reachesOne_of_step {n : ℕ} (h : ReachesOne (T n)) : ReachesOne n := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

theorem reachesOne_of_iterate {n k : ℕ} (h : ReachesOne (T^[k] n)) : ReachesOne n := by
  rcases h with ⟨j, hj⟩
  exact ⟨j + k, by rwa [Function.iterate_add_apply]⟩

theorem T_iterate_one_even (k : ℕ) : T^[2 * k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, T_one, T_two]

theorem T_iterate_one_odd (k : ℕ) : T^[2 * k + 1] 1 = 2 := by
  rw [Function.iterate_succ_apply', T_iterate_one_even, T_one]

/-- Strong-induction stopping-time criterion: if every integer `2 ≤ n ≤ S` drops below itself
in finitely many steps, then every positive integer `1 ≤ n ≤ S` reaches `1`. -/
theorem reaches_one_of_stopping_sweep (S : ℕ)
    (hsweep : ∀ n : ℕ, 2 ≤ n → n ≤ S → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
    ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnS
    by_cases h1 : n = 1
    · subst h1; exact reachesOne_one
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨k, _, hlt⟩ := hsweep n hn2 hnS
      have hpos : 1 ≤ T^[k] n := T_iterate_pos hn1 k
      exact reachesOne_of_iterate (ih (T^[k] n) hlt hpos (by omega))

/-- Odd-only stopping-time criterion: since every even `n ≥ 2` drops immediately (`T n = n / 2 < n`),
it suffices to check odd starts `3 ≤ n ≤ S`. -/
theorem reaches_one_of_odd_stopping_sweep (S : ℕ)
    (hsweep : ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ S → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
    ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n := by
  apply reaches_one_of_stopping_sweep S
  intro n hn2 hnS
  rcases Nat.even_or_odd n with hev | hodd
  · refine ⟨1, le_rfl, ?_⟩
    simp only [Function.iterate_one, T_even hev]
    omega
  · have hn3 : 3 ≤ n := by
      rcases hodd with ⟨m, rfl⟩
      omega
    exact hsweep n hodd hn3 hnS

end CubeRoot6Map
