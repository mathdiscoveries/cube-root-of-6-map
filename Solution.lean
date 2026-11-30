/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import CubeRoot6Map.PaperDraft2

import Mathlib.Tactic

/-!
# Palomar Solution: The Cube-Root-of-6 Map (145 Compared Theorems)

Zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4.35 + Mathlib proofs of all 145
compared theorems in `Challenge.lean`, bridging `CubeRoot6MapChallenge` to the full
`CubeRoot6Map` library (`Defs`, `Hidden3n`, `CycleBound`, `WeylTorus`, `OddRunDensity`,
`Examples`, and `PaperDraft2`).
-/

@[expose] public section

namespace CubeRoot6MapChallenge

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ### Core Definitions (syntactically identical to `Challenge.lean`) -/

/-- The cube root of 6: `β = 6^(1/3)`. -/
noncomputable def beta : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3)

/-- Exact integer cube root `⌊x^(1/3)⌋` for `x : ℕ`. -/
noncomputable def icbrt (x : ℕ) : ℕ :=
  Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3))

/-- Exact odd step of the cube-root-of-6 map: `⌊(⌊(48 n^3)^(1/3)⌋ + 1) / 2⌋`. -/
noncomputable def oddStep (n : ℕ) : ℕ :=
  (icbrt (48 * n ^ 3) + 1) / 2

/-- The cube-root-of-6 map `T`: halve even integers; send odd `n` to `round (n * 6^(1/3))`. -/
noncomputable def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else oddStep n

/-- Floor sibling `n ↦ ⌊n * 6^(1/3)⌋` on odd integers. -/
noncomputable def T_floor (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else icbrt (6 * n ^ 3)

/-- Ceiling sibling `n ↦ ⌈n * 6^(1/3)⌉` on odd integers. -/
noncomputable def T_ceil (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else icbrt (6 * n ^ 3) + 1

/-- Signed rounding error `e(n) = T(n) - β n`. -/
noncomputable def err (n : ℕ) : ℝ :=
  (T n : ℝ) - beta * (n : ℝ)

/-- Predicate expressing that the orbit of `n` eventually reaches `1`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- Open global convergence conjecture (unsettled, not claimed proved). -/
def CubeRoot6Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesOne n

/-- A single `d = 0` tripling block starting at `m`. -/
def IsTriplingBlock (m : ℕ) : Prop :=
  Odd m ∧ Odd (T m) ∧ Odd (T^[2] m) ∧ T^[3] m = 6 * m

/-- An orbit starting at `n` executes `j` consecutive `d = 0` tripling blocks. -/
def ExecutesTriplingPasses (n j : ℕ) : Prop :=
  ∀ r : ℕ, r < j → IsTriplingBlock (3 ^ r * n)

/-- A nontrivial periodic orbit of `T` represented from its least element `m` with period `L ≥ 1`. -/
structure NontrivialCycle where
  m : ℕ
  L : ℕ
  m_pos : 1 ≤ m
  L_pos : 1 ≤ L
  periodic : T^[L] m = m
  isMin : ∀ i : ℕ, i < L → m ≤ T^[i] m
  nontrivial : m ≠ 1 ∧ m ≠ 2

noncomputable def NontrivialCycle.oddIndices (C : NontrivialCycle) : Finset ℕ :=
  (Finset.range C.L).filter (fun i => T^[i] C.m % 2 = 1)

noncomputable def NontrivialCycle.evenIndices (C : NontrivialCycle) : Finset ℕ :=
  (Finset.range C.L).filter (fun i => T^[i] C.m % 2 = 0)

noncomputable def NontrivialCycle.a (C : NontrivialCycle) : ℕ := C.oddIndices.card

noncomputable def NontrivialCycle.b (C : NontrivialCycle) : ℕ := C.evenIndices.card

/-- Partial sum `2 ∑_{k < N} x^(2k+1) / (2k+1)` of `log ((1 + x)/(1 - x))`. -/
noncomputable def atanhPartial (N : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

/-- Standard probability Haar measure on `UnitAddTorus (Fin 2)`. -/
noncomputable def torusMeasure : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi (fun _ : Fin 2 => (AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Coerce a real pair `α : Fin 2 → ℝ` into `UnitAddTorus (Fin 2)`. -/
def toTorus (α : Fin 2 → ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (α i : UnitAddCircle)

/-- The Kronecker orbit point `x₀ + k • toTorus α` on `UnitAddTorus (Fin 2)`. -/
def kroneckerPt (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ) (k : ℕ) : UnitAddTorus (Fin 2) :=
  x₀ + (k : ℤ) • toTorus α

/-- `HasOddRun n r` holds when `n, T n, ..., T^[r - 1] n` are all odd (`run(n) ≥ r`). -/
def HasOddRun (n r : ℕ) : Prop :=
  ∀ i : ℕ, i < r → Odd (T^[i] n)

/-- Canonical bijection from `Fin 4` to the four odd three-step offsets `{-3, -1, +1, +3}`. -/
def oddDigitInt (d : Fin 4) : ℤ :=
  2 * (d.val : ℤ) - 3

/-- Real digit value at index `j` of a finite odd word `w : Fin t → Fin 4` (zero beyond `t`). -/
def wordDigit {t : ℕ} (w : Fin t → Fin 4) (j : ℕ) : ℝ :=
  if h : j < t then (oddDigitInt (w ⟨j, h⟩) : ℝ) else 0

/-- Linear error recursion along an odd-digit word `w : Fin t → Fin 4`. -/
noncomputable def cellErr {t : ℕ} (w : Fin t → Fin 4) (e₀ e₁ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | 1 => e₁
  | 2 => wordDigit w 0 - beta ^ 2 * e₀ - beta * e₁
  | m + 3 => 6 * cellErr w e₀ e₁ m + wordDigit w (m + 1) - beta * wordDigit w m

/-- Homogeneous linear part of `cellErr w e₀ e₁ m`. -/
noncomputable def cellLin (m : ℕ) (e₀ e₁ : ℝ) : ℝ :=
  match m % 3 with
  | 0 => (6 : ℝ) ^ (m / 3) * e₀
  | 1 => (6 : ℝ) ^ (m / 3) * e₁
  | _ => (6 : ℝ) ^ (m / 3) * (-(beta ^ 2 * e₀ + beta * e₁))

/-- Open convex polygon cell `C_w ⊆ (-1/2, 1/2)^2` realizing odd-digit word `w`. -/
def cellSet {t : ℕ} (w : Fin t → Fin 4) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ m : ℕ, m < t + 2 → |cellErr w p.1 p.2 m| < 1 / 2}

/-- Union `U_t = ⋃ w, C_w ⊆ (-1/2, 1/2)^2` of all odd-run cells of word length `t`. -/
def oddRunRegion (t : ℕ) : Set (ℝ × ℝ) :=
  ⋃ w : Fin t → Fin 4, cellSet w

/-- Euclidean area `p_t = Area(U_t)` appearing in Theorem 5. -/
noncomputable def oddRunArea (t : ℕ) : ℝ :=
  (volume (oddRunRegion t)).toReal

/-- Open unit error square `(-1/2, 1/2)^2`. -/
def openErrSquare : Set (ℝ × ℝ) :=
  Set.Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)

/-- Closed unit error square `[-1/2, 1/2]^2`. -/
def closedErrSquare : Set (ℝ × ℝ) :=
  Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-(1 / 2) : ℝ) (1 / 2)

/-- Area-preserving torus embedding `(e₀, e₁) ↦ ((1 - e₀)/2, (1 - β e₀ - e₁)/2) mod ℤ^2`. -/
noncomputable def torusEmbed (p : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  (Homeomorph.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
    ((((1 - p.1) / 2 : ℝ) : UnitAddCircle), (((1 - beta * p.1 - p.2) / 2 : ℝ) : UnitAddCircle))

/-- Starting torus point `(β/2, β^2/2) mod ℤ^2` for odd integers `n = 2k + 1`. -/
noncomputable def oddStartX0 : UnitAddTorus (Fin 2) :=
  toTorus (fun i => if i = 0 then beta / 2 else beta ^ 2 / 2)

/-- Kronecker rotation vector `(β, β^2)`. -/
noncomputable def betaVec : Fin 2 → ℝ :=
  fun i => if i = 0 then beta else beta ^ 2

/-! ### Private Bridge Lemmas between `CubeRoot6MapChallenge` and `CubeRoot6Map` -/

private theorem beta_eq : beta = CubeRoot6Map.beta := rfl

private theorem icbrt_eq (x : ℕ) : icbrt x = CubeRoot6Map.icbrt x :=
  (CubeRoot6Map.icbrt_eq_natFloor_rpow x).symm

private theorem oddStep_eq (n : ℕ) : oddStep n = CubeRoot6Map.oddStep n := by
  unfold oddStep CubeRoot6Map.oddStep
  rw [icbrt_eq]

private theorem T_eq_fun : T = CubeRoot6Map.T := by
  funext n
  unfold T CubeRoot6Map.T
  rw [oddStep_eq]

private theorem T_eq (n : ℕ) : T n = CubeRoot6Map.T n :=
  congrFun T_eq_fun n

private theorem T_iter_eq (k n : ℕ) : T^[k] n = CubeRoot6Map.T^[k] n := by
  rw [T_eq_fun]

private theorem T_floor_eq_fun : T_floor = CubeRoot6Map.T_floor := by
  funext n
  unfold T_floor CubeRoot6Map.T_floor
  rw [icbrt_eq]

private theorem T_floor_eq (n : ℕ) : T_floor n = CubeRoot6Map.T_floor n :=
  congrFun T_floor_eq_fun n

private theorem T_ceil_eq_fun : T_ceil = CubeRoot6Map.T_ceil := by
  funext n
  unfold T_ceil CubeRoot6Map.T_ceil
  rw [icbrt_eq]

private theorem T_ceil_eq (n : ℕ) : T_ceil n = CubeRoot6Map.T_ceil n :=
  congrFun T_ceil_eq_fun n

private theorem err_eq (n : ℕ) : err n = CubeRoot6Map.err n := by
  unfold err CubeRoot6Map.err
  rw [T_eq, beta_eq]

private theorem reachesOne_eq (n : ℕ) : ReachesOne n = CubeRoot6Map.ReachesOne n := by
  unfold ReachesOne CubeRoot6Map.ReachesOne
  rw [T_eq_fun]

private theorem conjecture_eq : CubeRoot6Conjecture = CubeRoot6Map.CubeRoot6Conjecture := by
  unfold CubeRoot6Conjecture CubeRoot6Map.CubeRoot6Conjecture
  simp only [reachesOne_eq]

private theorem isTriplingBlock_eq (m : ℕ) :
    IsTriplingBlock m = CubeRoot6Map.IsTriplingBlock m := by
  unfold IsTriplingBlock CubeRoot6Map.IsTriplingBlock
  rw [T_eq_fun]

private theorem executesTriplingPasses_eq (n j : ℕ) :
    ExecutesTriplingPasses n j = CubeRoot6Map.ExecutesTriplingPasses n j := by
  unfold ExecutesTriplingPasses CubeRoot6Map.ExecutesTriplingPasses
  simp only [isTriplingBlock_eq]

private def NontrivialCycle.toLib (C : NontrivialCycle) : CubeRoot6Map.NontrivialCycle where
  m := C.m
  L := C.L
  m_pos := C.m_pos
  L_pos := C.L_pos
  periodic := by rw [← T_iter_eq]; exact C.periodic
  isMin := fun i hi => by rw [← T_iter_eq]; exact C.isMin i hi
  nontrivial := C.nontrivial

private def NontrivialCycle.ofLib (C : CubeRoot6Map.NontrivialCycle) : NontrivialCycle where
  m := C.m
  L := C.L
  m_pos := C.m_pos
  L_pos := C.L_pos
  periodic := by rw [T_iter_eq]; exact C.periodic
  isMin := fun i hi => by rw [T_iter_eq]; exact C.isMin i hi
  nontrivial := C.nontrivial

private theorem NontrivialCycle.oddIndices_eq (C : NontrivialCycle) :
    C.oddIndices = C.toLib.oddIndices := by
  unfold oddIndices CubeRoot6Map.NontrivialCycle.oddIndices toLib
  simp only [T_eq_fun]

private theorem NontrivialCycle.evenIndices_eq (C : NontrivialCycle) :
    C.evenIndices = C.toLib.evenIndices := by
  unfold evenIndices CubeRoot6Map.NontrivialCycle.evenIndices toLib
  simp only [T_eq_fun]

private theorem NontrivialCycle.a_eq (C : NontrivialCycle) : C.a = C.toLib.a := by
  unfold a CubeRoot6Map.NontrivialCycle.a
  rw [C.oddIndices_eq]

private theorem NontrivialCycle.b_eq (C : NontrivialCycle) : C.b = C.toLib.b := by
  unfold b CubeRoot6Map.NontrivialCycle.b
  rw [C.evenIndices_eq]

private theorem atanhPartial_eq (N : ℕ) (x : ℝ) :
    atanhPartial N x = CubeRoot6Map.atanhPartial N x := rfl

private theorem torusMeasure_eq : torusMeasure = CubeRoot6Map.torusMeasure := rfl
private theorem toTorus_eq : toTorus = CubeRoot6Map.toTorus := rfl
private theorem kroneckerPt_eq : kroneckerPt = CubeRoot6Map.kroneckerPt := rfl

private theorem hasOddRun_eq (n r : ℕ) : HasOddRun n r = CubeRoot6Map.HasOddRun n r := by
  unfold HasOddRun CubeRoot6Map.HasOddRun
  rw [T_eq_fun]

private def fin4ToOddDigit : Fin 4 ≃ CubeRoot6Map.OddDigit where
  toFun
    | ⟨0, _⟩ => .neg3
    | ⟨1, _⟩ => .neg1
    | ⟨2, _⟩ => .pos1
    | ⟨3, _⟩ => .pos3
  invFun
    | .neg3 => ⟨0, by omega⟩
    | .neg1 => ⟨1, by omega⟩
    | .pos1 => ⟨2, by omega⟩
    | .pos3 => ⟨3, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

private theorem oddDigitInt_eq (d : Fin 4) :
    oddDigitInt d = (fin4ToOddDigit d).toInt := by
  fin_cases d <;> rfl

private def wordEquiv (t : ℕ) : (Fin t → Fin 4) ≃ (Fin t → CubeRoot6Map.OddDigit) :=
  Equiv.arrowCongr (Equiv.refl (Fin t)) fin4ToOddDigit

private theorem wordDigit_eq {t : ℕ} (w : Fin t → Fin 4) (j : ℕ) :
    wordDigit w j = CubeRoot6Map.wordDigit (wordEquiv t w) j := by
  unfold wordDigit CubeRoot6Map.wordDigit
  split_ifs with h
  · simp only [wordEquiv, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_symm,
      Equiv.refl_apply, oddDigitInt_eq]
  · rfl

private theorem cellErr_eq {t : ℕ} (w : Fin t → Fin 4) (e₀ e₁ : ℝ) (m : ℕ) :
    cellErr w e₀ e₁ m = CubeRoot6Map.cellErr (wordEquiv t w) e₀ e₁ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => simp only [cellErr, CubeRoot6Map.cellErr, wordDigit_eq, beta_eq]
    | k + 3 =>
      simp only [cellErr, CubeRoot6Map.cellErr, wordDigit_eq, beta_eq]
      rw [ih k (by omega)]

private theorem cellLin_eq (m : ℕ) (e₀ e₁ : ℝ) :
    cellLin m e₀ e₁ = CubeRoot6Map.cellLin m e₀ e₁ := rfl

private theorem cellSet_eq {t : ℕ} (w : Fin t → Fin 4) :
    cellSet w = CubeRoot6Map.cellSet (wordEquiv t w) := by
  ext p
  simp only [cellSet, CubeRoot6Map.cellSet, Set.mem_ofPred_eq, cellErr_eq]

private theorem oddRunRegion_eq (t : ℕ) :
    oddRunRegion t = CubeRoot6Map.oddRunRegion t := by
  ext p
  simp only [oddRunRegion, CubeRoot6Map.oddRunRegion, Set.mem_iUnion, cellSet_eq]
  exact ⟨fun ⟨w, hw⟩ => ⟨wordEquiv t w, hw⟩,
    fun ⟨w', hw'⟩ => ⟨(wordEquiv t).symm w', by simpa using hw'⟩⟩

private theorem oddRunArea_eq (t : ℕ) :
    oddRunArea t = CubeRoot6Map.oddRunArea t := by
  unfold oddRunArea CubeRoot6Map.oddRunArea
  rw [oddRunRegion_eq]

private theorem openErrSquare_eq : openErrSquare = CubeRoot6Map.openErrSquare := rfl
private theorem closedErrSquare_eq : closedErrSquare = CubeRoot6Map.closedErrSquare := rfl
private theorem torusEmbed_eq : torusEmbed = CubeRoot6Map.torusEmbed := rfl
private theorem oddStartX0_eq : oddStartX0 = CubeRoot6Map.oddStartX0 := rfl
private theorem betaVec_eq : betaVec = CubeRoot6Map.betaVec := rfl

/-! ### Part 1: Core Definitions and Proposition 1 (34 Theorems) -/

theorem icbrt_le (x : ℕ) : (icbrt x) ^ 3 ≤ x := by
  rw [icbrt_eq]; exact CubeRoot6Map.icbrt_le x

theorem lt_succ_icbrt (x : ℕ) : x < (icbrt x + 1) ^ 3 := by
  rw [icbrt_eq]; exact CubeRoot6Map.lt_succ_icbrt x

theorem icbrt_eq_iff (x q : ℕ) : icbrt x = q ↔ q ^ 3 ≤ x ∧ x < (q + 1) ^ 3 := by
  rw [icbrt_eq]; exact CubeRoot6Map.icbrt_eq_iff x q

theorem T_even {n : ℕ} (hn : Even n) : T n = n / 2 := by
  rw [T_eq]; exact CubeRoot6Map.T_even hn

theorem T_odd {n : ℕ} (hn : Odd n) : T n = oddStep n := by
  rw [T_eq, oddStep_eq]; exact CubeRoot6Map.T_odd hn

theorem T_two_mul (k : ℕ) : T (2 * k) = k := by
  rw [T_eq]; exact CubeRoot6Map.T_two_mul k

theorem T_one : T 1 = 2 := by rw [T_eq]; exact CubeRoot6Map.T_one
theorem T_two : T 2 = 1 := by rw [T_eq]; exact CubeRoot6Map.T_two
theorem beta_pos : 0 < beta := CubeRoot6Map.beta_pos
theorem beta_nonneg : 0 ≤ beta := CubeRoot6Map.beta_nonneg
theorem beta_cube : beta ^ 3 = 6 := CubeRoot6Map.beta_cube
theorem one_lt_beta : 1 < beta := CubeRoot6Map.one_lt_beta
theorem beta_lt_eleven_sixths : beta < 11 / 6 := CubeRoot6Map.beta_lt_eleven_sixths
theorem beta_lt_two : beta < 2 := CubeRoot6Map.beta_lt_two

theorem linIndep_one_beta_betaSq (a b c : ℤ)
    (h : (a : ℝ) + (b : ℝ) * beta + (c : ℝ) * beta ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  CubeRoot6Map.linIndep_one_beta_betaSq a b c h

theorem irrational_beta : Irrational beta := CubeRoot6Map.irrational_beta

theorem fortyEight_mul_cube_ne_cube (n q : ℕ) (hn : 1 ≤ n) : q ^ 3 ≠ 48 * n ^ 3 :=
  CubeRoot6Map.fortyEight_mul_cube_ne_cube n q hn

theorem fortyEight_mul_cube_ne_odd_cube (n : ℕ) (k : ℤ) :
    ((48 * n ^ 3 : ℕ) : ℤ) ≠ (2 * k + 1) ^ 3 :=
  CubeRoot6Map.fortyEight_mul_cube_ne_odd_cube n k

theorem mul_beta_ne_half_int (n : ℕ) (k : ℤ) : (n : ℝ) * beta ≠ (k : ℝ) + 1 / 2 :=
  CubeRoot6Map.mul_beta_ne_half_int n k

theorem oddStep_eq_iff_cube {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    oddStep n = m ↔ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3 := by
  rw [oddStep_eq]; exact CubeRoot6Map.oddStep_eq_iff_cube hn hm

theorem oddStep_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ oddStep n := by
  rw [oddStep_eq]; exact CubeRoot6Map.oddStep_ge_two hn

theorem T_odd_eq_iff_cube {n m : ℕ} (hodd : Odd n) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    T n = m ↔ (2 * m - 1) ^ 3 < 48 * n ^ 3 ∧ 48 * n ^ 3 < (2 * m + 1) ^ 3 := by
  rw [T_eq]; exact CubeRoot6Map.T_odd_eq_iff_cube hodd hn hm

theorem T_odd_eq_iff_real {n m : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    T n = m ↔ |(m : ℝ) - (n : ℝ) * beta| < 1 / 2 := by
  rw [T_eq]; exact CubeRoot6Map.T_odd_eq_iff_real hodd hn

theorem T_odd_eq_round {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) :
    (T n : ℤ) = round ((n : ℝ) * beta) := by
  rw [T_eq]; exact CubeRoot6Map.T_odd_eq_round hodd hn

theorem T_odd_unique_nearest_int {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n)
    (k : ℤ) (hk : k ≠ (T n : ℤ)) :
    |((T n : ℕ) : ℝ) - (n : ℝ) * beta| < |(k : ℝ) - (n : ℝ) * beta| := by
  rw [T_eq] at hk ⊢; exact CubeRoot6Map.T_odd_unique_nearest_int hodd hn k hk

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  rw [T_eq]; exact CubeRoot6Map.T_pos hn

theorem T_iterate_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  rw [T_iter_eq]; exact CubeRoot6Map.T_iterate_pos hn k

theorem abs_err_lt_half {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) : |err n| < 1 / 2 := by
  rw [err_eq]; exact CubeRoot6Map.abs_err_lt_half hodd hn

theorem err_ne_zero {n : ℕ} (hn : 1 ≤ n) : err n ≠ 0 := by
  rw [err_eq]; exact CubeRoot6Map.err_ne_zero hn

theorem T_odd_gt_self {n : ℕ} (hodd : Odd n) (hn : 1 ≤ n) : n < T n := by
  rw [T_eq]; exact CubeRoot6Map.T_odd_gt_self hodd hn

theorem T_iterate_one_even (k : ℕ) : T^[2 * k] 1 = 1 := by
  rw [T_iter_eq]; exact CubeRoot6Map.T_iterate_one_even k

theorem T_iterate_one_odd (k : ℕ) : T^[2 * k + 1] 1 = 2 := by
  rw [T_iter_eq]; exact CubeRoot6Map.T_iterate_one_odd k

theorem reaches_one_of_stopping_sweep (S : ℕ)
    (hsweep : ∀ n : ℕ, 2 ≤ n → n ≤ S → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
    ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n := by
  simp only [reachesOne_eq]
  rw [T_eq_fun] at hsweep
  exact CubeRoot6Map.reaches_one_of_stopping_sweep S hsweep

theorem reaches_one_of_odd_stopping_sweep (S : ℕ)
    (hsweep : ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ S → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
    ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n := by
  simp only [reachesOne_eq]
  rw [T_eq_fun] at hsweep
  exact CubeRoot6Map.reaches_one_of_odd_stopping_sweep S hsweep

/-! ### Part 2: Hidden `3n` Structure and Elementary Descents (18 Theorems) -/

theorem beta_error_sum_lt : (beta ^ 2 + beta + 1) / 2 < 223 / 72 :=
  CubeRoot6Map.beta_error_sum_lt

theorem three_odd_steps_error_eq (n : ℕ) :
    ((T^[3] n : ℤ) - 6 * (n : ℤ) : ℝ) =
      beta ^ 2 * err n + beta * err (T n) + err (T^[2] n) := by
  simp only [err_eq, T_eq_fun]; exact CubeRoot6Map.three_odd_steps_error_eq n

theorem abs_three_odd_offset_lt_beta_bound {n : ℕ} (hn : 1 ≤ n)
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T^[2] n)) :
    |((T^[3] n : ℤ) - 6 * (n : ℤ) : ℝ)| < (beta ^ 2 + beta + 1) / 2 := by
  rw [T_eq_fun] at h1 h2 ⊢
  exact CubeRoot6Map.abs_three_odd_offset_lt_beta_bound hn h0 h1 h2

theorem three_odd_steps_offset_abs_le_three {n : ℕ} (hn : 1 ≤ n)
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T^[2] n)) :
    |(T^[3] n : ℤ) - 6 * (n : ℤ)| ≤ 3 := by
  rw [T_eq_fun] at h1 h2 ⊢
  exact CubeRoot6Map.three_odd_steps_offset_abs_le_three hn h0 h1 h2

theorem three_odd_steps_offset_mem {n : ℕ} (hn : 1 ≤ n)
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T^[2] n)) :
    ∃ d : ℤ, d ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) ∧
      (T^[3] n : ℤ) = 6 * (n : ℤ) + d ∧
      (d : ℝ) = beta ^ 2 * err n + beta * err (T n) + err (T^[2] n) := by
  simp only [err_eq]
  rw [T_eq_fun] at h1 h2 ⊢
  exact CubeRoot6Map.three_odd_steps_offset_mem hn h0 h1 h2

theorem three_odd_steps_d_zero {n : ℕ} (h0 : Odd n) (hd0 : T^[3] n = 6 * n) :
    Even (T^[3] n) ∧ T^[4] n = 3 * n ∧ Odd (T^[4] n) := by
  rw [T_eq_fun] at hd0 ⊢
  exact CubeRoot6Map.three_odd_steps_d_zero h0 hd0

theorem three_odd_steps_odd_iff_offset_odd (n : ℕ) :
    Odd (T^[3] n) ↔ Odd ((T^[3] n : ℤ) - 6 * (n : ℤ)) := by
  rw [T_eq_fun]; exact CubeRoot6Map.three_odd_steps_odd_iff_offset_odd n

theorem three_odd_steps_offset_eq_round {n : ℕ} (hn : 1 ≤ n) (h2 : Odd (T^[2] n)) :
    (T^[3] n : ℤ) - 6 * (n : ℤ) = round (beta ^ 2 * err n + beta * err (T n)) := by
  simp only [err_eq]
  rw [T_eq_fun] at h2 ⊢
  exact CubeRoot6Map.three_odd_steps_offset_eq_round hn h2

theorem IsTriplingBlock_step4 {m : ℕ} (h : IsTriplingBlock m) : T^[4] m = 3 * m := by
  rw [isTriplingBlock_eq] at h
  rw [T_iter_eq]
  exact CubeRoot6Map.IsTriplingBlock.step4 h

theorem executesTriplingPasses_orbit {n j : ℕ} (h : ExecutesTriplingPasses n j) :
    ∀ r : ℕ, r ≤ j → T^[4 * r] n = 3 ^ r * n := by
  rw [executesTriplingPasses_eq] at h
  simp only [T_iter_eq]
  exact CubeRoot6Map.executesTriplingPasses_orbit h

theorem executesTriplingPasses_of_orbit {n j : ℕ}
    (h : ∀ r : ℕ, r < j → IsTriplingBlock (T^[4 * r] n)) :
    ExecutesTriplingPasses n j := by
  rw [executesTriplingPasses_eq]
  simp only [isTriplingBlock_eq, T_iter_eq] at h
  exact CubeRoot6Map.executesTriplingPasses_of_orbit h

theorem tripling_passes_scaling {n j : ℕ} (hn : 1 ≤ n) (h : ExecutesTriplingPasses n j) :
    ∀ r : ℕ, r < j →
      T (3 ^ r * n) = 3 ^ r * T n ∧
      T^[2] (3 ^ r * n) = 3 ^ r * T^[2] n ∧
      err (3 ^ r * n) = (3 : ℝ) ^ r * err n ∧
      err (3 ^ r * T n) = (3 : ℝ) ^ r * err (T n) ∧
      err (3 ^ r * T^[2] n) = (3 : ℝ) ^ r * err (T^[2] n) := by
  rw [executesTriplingPasses_eq] at h
  simp only [err_eq, T_eq_fun]
  exact CubeRoot6Map.tripling_passes_scaling hn h

theorem tripling_passes_error_bound {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (h : ExecutesTriplingPasses n j) :
    |err n| < 1 / (2 * (3 : ℝ) ^ (j - 1)) := by
  rw [executesTriplingPasses_eq] at h
  rw [err_eq]
  exact CubeRoot6Map.tripling_passes_error_bound hn hj h

theorem tripling_passes_length_bound {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (h : ExecutesTriplingPasses n j) :
    (3 : ℝ) ^ (j - 1) < 1 / (2 * |err n|) := by
  rw [executesTriplingPasses_eq] at h
  rw [err_eq]
  exact CubeRoot6Map.tripling_passes_length_bound hn hj h

theorem no_infinite_3n_channel {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ j : ℕ, ExecutesTriplingPasses n j := by
  simp only [executesTriplingPasses_eq]
  exact CubeRoot6Map.no_infinite_3n_channel hn

theorem no_infinite_3n_channel_orbit {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ r : ℕ, IsTriplingBlock (T^[4 * r] n) := by
  simp only [isTriplingBlock_eq, T_iter_eq]
  exact CubeRoot6Map.no_infinite_3n_channel_orbit hn

theorem easy_descent_two_steps {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (heven : Even (T n)) :
    T^[2] n < n := by
  rw [T_eq_fun] at heven ⊢
  exact CubeRoot6Map.easy_descent_two_steps hodd hn heven

theorem easy_descent_four_steps {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hodd1 : Odd (T n)) (hdvd4 : 4 ∣ T^[2] n) :
    T^[4] n < n := by
  rw [T_eq_fun] at hodd1 hdvd4 ⊢
  exact CubeRoot6Map.easy_descent_four_steps hodd hn hodd1 hdvd4

/-! ### Part 3: Cycle Bounds and Unimodular Cycle Floors (39 Theorems) -/

theorem NontrivialCycle_a_add_b (C : NontrivialCycle) : C.a + C.b = C.L := by
  rw [C.a_eq, C.b_eq]; exact C.toLib.a_add_b

theorem NontrivialCycle_iterate_mod (C : NontrivialCycle) (k : ℕ) :
    T^[k] C.m = T^[k % C.L] C.m := by
  simp only [T_iter_eq]; exact C.toLib.iterate_mod k

theorem NontrivialCycle_min_le_iterate (C : NontrivialCycle) (k : ℕ) :
    C.m ≤ T^[k] C.m := by
  rw [T_iter_eq]; exact C.toLib.min_le_iterate k

theorem NontrivialCycle_m_odd (C : NontrivialCycle) : Odd C.m := C.toLib.m_odd
theorem NontrivialCycle_three_le_m (C : NontrivialCycle) : 3 ≤ C.m := C.toLib.three_le_m

theorem NontrivialCycle_a_pos (C : NontrivialCycle) : 1 ≤ C.a := by
  rw [C.a_eq]; exact C.toLib.a_pos

theorem NontrivialCycle_b_pos (C : NontrivialCycle) : 1 ≤ C.b := by
  rw [C.b_eq]; exact C.toLib.b_pos

theorem NontrivialCycle_not_reachesOne (C : NontrivialCycle) : ¬ ReachesOne C.m := by
  rw [reachesOne_eq]; exact C.toLib.not_reachesOne

theorem NontrivialCycle_sweep_lt_m (C : NontrivialCycle) (S : ℕ)
    (hsweep : ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n) : S < C.m := by
  simp only [reachesOne_eq] at hsweep
  exact C.toLib.sweep_lt_m S hsweep

theorem six_pow_ne_two_pow {a b : ℕ} (ha : 1 ≤ a) : 6 ^ a ≠ 2 ^ (3 * b) :=
  CubeRoot6Map.six_pow_ne_two_pow ha

theorem mul_log_beta_ne_mul_log_two {a b : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * Real.log beta ≠ (b : ℝ) * Real.log 2 :=
  CubeRoot6Map.mul_log_beta_ne_mul_log_two ha

theorem abs_log_one_add_lt {t δ : ℝ} (hδ1 : δ < 1) (ht : |t| < δ) :
    |Real.log (1 + t)| < -Real.log (1 - δ) :=
  CubeRoot6Map.abs_log_one_add_lt hδ1 ht

theorem cycle_log_sum_identity (C : NontrivialCycle) :
    (C.b : ℝ) * Real.log 2 - (C.a : ℝ) * Real.log beta =
      ∑ i ∈ C.oddIndices, Real.log (1 + err (T^[i] C.m) / (beta * (T^[i] C.m : ℝ))) := by
  rw [C.a_eq, C.b_eq, C.oddIndices_eq]
  simp only [err_eq, T_eq_fun]
  exact CubeRoot6Map.cycle_log_sum_identity C.toLib

theorem cycle_abs_log_diff_lt (C : NontrivialCycle) :
    |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| <
      -(C.a : ℝ) * Real.log (1 - 1 / (2 * beta * (C.m : ℝ))) := by
  rw [C.a_eq, C.b_eq]; exact CubeRoot6Map.cycle_abs_log_diff_lt C.toLib

theorem cycle_min_lt_bound (C : NontrivialCycle) :
    (C.m : ℝ) <
      1 / (2 * beta * (1 - Real.exp (-|(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)))) := by
  rw [C.a_eq, C.b_eq]; exact CubeRoot6Map.cycle_min_lt_bound C.toLib

theorem cycle_diff_lt_of_sweep (C : NontrivialCycle) (S : ℕ) (hS : 1 ≤ S)
    (hsweep : ∀ n : ℕ, 1 ≤ n → n ≤ S → ReachesOne n) :
    S < C.m ∧
      |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| <
        -(C.a : ℝ) * Real.log (1 - 1 / (2 * beta * (S : ℝ))) := by
  simp only [reachesOne_eq] at hsweep
  rw [C.a_eq, C.b_eq]
  exact CubeRoot6Map.cycle_diff_lt_of_sweep C.toLib S hS hsweep

theorem inv_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) ≤ 1 / u + 1 :=
  CubeRoot6Map.inv_one_sub_exp_neg_le hu

theorem exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 :=
  CubeRoot6Map.exp_neg_le_quadratic hu

theorem cycle_non_nearest_bound (C : NontrivialCycle)
    (hfar : Real.log 2 / 2 ≤ |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2|) :
    (C.m : ℝ) < (C.a : ℝ) / (beta * Real.log 2) + 1 / (2 * beta) := by
  rw [C.a_eq, C.b_eq] at hfar
  rw [C.a_eq]
  exact CubeRoot6Map.cycle_non_nearest_bound C.toLib hfar

theorem log_one_add_div_one_sub_bounds (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    atanhPartial N x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        atanhPartial N x + 2 * x ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2)) :=
  CubeRoot6Map.log_one_add_div_one_sub_bounds N hx0 hx1

theorem log_two_bounds :
    (693147180559945309417 : ℝ) / 10 ^ 21 ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945309418 : ℝ) / 10 ^ 21 :=
  CubeRoot6Map.log_two_bounds

theorem log_three_bounds :
    (1098612288668109691395 : ℝ) / 10 ^ 21 ≤ Real.log 3 ∧
      Real.log 3 ≤ (1098612288668109691396 : ℝ) / 10 ^ 21 :=
  CubeRoot6Map.log_three_bounds

theorem log_beta_eq : Real.log beta = (Real.log 2 + Real.log 3) / 3 :=
  CubeRoot6Map.log_beta_eq

theorem log_beta_bounds :
    (1791759469228055000812 : ℝ) / (3 * 10 ^ 21) ≤ Real.log beta ∧
      Real.log beta ≤ (1791759469228055000814 : ℝ) / (3 * 10 ^ 21) :=
  CubeRoot6Map.log_beta_bounds

theorem beta_tight_bounds :
    (1817120592832 : ℝ) / 10 ^ 12 < beta ∧ beta < (1817120592833 : ℝ) / 10 ^ 12 :=
  CubeRoot6Map.beta_tight_bounds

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
      |(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ) :=
  CubeRoot6Map.unimodular_linear_form_lower_bound q₀ p₀ q₁ p₁ c hq₀ hq₁ hdet hsign hc a b ha hL

theorem cycle_min_lt_of_ratio_ge (C : NontrivialCycle) {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hu₀_lt : u₀ < 2)
    (hratio : u₀ ≤ |(C.a : ℝ) * Real.log beta - (C.b : ℝ) * Real.log 2| / (C.a : ℝ)) :
    (C.m : ℝ) < 1 / (2 * beta * (u₀ * (1 - u₀ / 2))) := by
  rw [C.a_eq, C.b_eq] at hratio
  exact CubeRoot6Map.cycle_min_lt_of_ratio_ge C.toLib hu₀ hu₀_lt hratio

theorem cycle_min_lt_of_length_le_20 (C : NontrivialCycle) (hL : C.L ≤ 20) :
    (C.m : ℝ) < 8814 / 100 :=
  CubeRoot6Map.cycle_min_lt_of_length_le_20 C.toLib hL

theorem cycle_min_le_88_of_length_le_20 (C : NontrivialCycle) (hL : C.L ≤ 20) :
    C.m ≤ 88 :=
  CubeRoot6Map.cycle_min_le_88_of_length_le_20 C.toLib hL

theorem cycle_min_lt_of_length_le_400 (C : NontrivialCycle) (hL : C.L ≤ 400) :
    (C.m : ℝ) < 2095214 / 100 :=
  CubeRoot6Map.cycle_min_lt_of_length_le_400 C.toLib hL

theorem cycle_min_lt_of_length_le_3000 (C : NontrivialCycle) (hL : C.L ≤ 3000) :
    (C.m : ℝ) < 1257488479 / 100 :=
  CubeRoot6Map.cycle_min_lt_of_length_le_3000 C.toLib hL

theorem cycle_min_lt_of_length_lt_88369 (C : NontrivialCycle) (hL : C.L < 88369) :
    (C.m : ℝ) < 708000000 :=
  CubeRoot6Map.cycle_min_lt_of_length_lt_88369 C.toLib hL

theorem cycle_length_ge_88369_of_min_gt (C : NontrivialCycle) (hm : 2000000001 < C.m) :
    88369 ≤ C.L :=
  CubeRoot6Map.cycle_length_ge_88369_of_min_gt C.toLib hm

theorem cycle_min_lt_of_length_lt_266345 (C : NontrivialCycle) (hL : C.L < 266345) :
    (C.m : ℝ) < 3620904122 :=
  CubeRoot6Map.cycle_min_lt_of_length_lt_266345 C.toLib hL

theorem cycle_length_ge_266345_of_min_gt (C : NontrivialCycle) (hm : 3621000001 < C.m) :
    266345 ≤ C.L :=
  CubeRoot6Map.cycle_length_ge_266345_of_min_gt C.toLib hm

theorem cycle_length_ge_266345_of_sweep
    (hsweep : ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ 3621000001 → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3621000001 → ReachesOne n) ∧
      ∀ C : NontrivialCycle, 266345 ≤ C.L := by
  rw [T_eq_fun] at hsweep
  have h := CubeRoot6Map.cycle_length_ge_266345_of_sweep hsweep
  refine ⟨fun n hn1 hnS => by rw [reachesOne_eq]; exact h.1 n hn1 hnS,
    fun C => h.2 C.toLib⟩

theorem cycle_floor_266345_critical_pair :
    143069 + 123276 = 266345 ∧
    (10869697130 : ℝ) <
      1 / (2 * beta *
        (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069))) ∧
    1 / (2 * beta *
        (1 - Real.exp (-|(143069 : ℝ) * Real.log beta - (123276 : ℝ) * Real.log 2| / 143069))) <
      10869697132 :=
  CubeRoot6Map.cycle_floor_266345_critical_pair

theorem cycle_bound_free_pair_floor_266345 :
    (∀ a b : ℕ, 1 ≤ a → a + b < 266345 →
      1 / (2 * beta *
        (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
        3620904122) ∧
    (∀ a b : ℕ, 1 ≤ a → a + b = 266345 → (a, b) ≠ (143069, 123276) →
      1 / (2 * beta *
        (1 - Real.exp (-|(a : ℝ) * Real.log beta - (b : ℝ) * Real.log 2| / (a : ℝ)))) <
        3620904122) :=
  CubeRoot6Map.cycle_bound_free_pair_floor_266345

theorem mutation_control_88369_bracket :
    (2000000001 : ℝ) <
      1 / (2 * beta *
        (1 - Real.exp (-|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468))) ∧
    1 / (2 * beta *
        (1 - Real.exp (-|(47468 : ℝ) * Real.log beta - (40901 : ℝ) * Real.log 2| / 47468))) <
      3621000001 :=
  CubeRoot6Map.mutation_control_88369_bracket

theorem cubeRoot6Conjecture_iff_no_nontrivial_cycle_and_bounded :
    CubeRoot6Conjecture ↔
      (IsEmpty NontrivialCycle ∧ ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B) := by
  rw [conjecture_eq, T_eq_fun]
  have h := CubeRoot6Map.cubeRoot6Conjecture_iff_no_nontrivial_cycle_and_bounded
  refine h.trans ⟨fun ⟨hno, hbdd⟩ => ⟨⟨fun C => hno.false C.toLib⟩, hbdd⟩,
    fun ⟨hno, hbdd⟩ => ⟨⟨fun C => hno.false (NontrivialCycle.ofLib C)⟩, hbdd⟩⟩

/-! ### Part 4: 2D Weyl Equidistribution on `UnitAddTorus (Fin 2)` (5 Theorems) -/

theorem weyl_mFourier (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (h : Fin 2 → ℤ) :
    Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, UnitAddTorus.mFourier h (kroneckerPt x₀ α k))
      atTop (𝓝 (∫ x, UnitAddTorus.mFourier h x ∂torusMeasure)) :=
  CubeRoot6Map.weyl_mFourier x₀ α hindep h

theorem weyl_continuous_complex (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (f : C(UnitAddTorus (Fin 2), ℂ)) :
    Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k))
      atTop (𝓝 (∫ x, f x ∂torusMeasure)) :=
  CubeRoot6Map.weyl_continuous_complex x₀ α hindep f

theorem weyl_continuous_real (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (f : C(UnitAddTorus (Fin 2), ℝ)) :
    Tendsto
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k))
      atTop (𝓝 (∫ x, f x ∂torusMeasure)) :=
  CubeRoot6Map.weyl_continuous_real x₀ α hindep f

theorem weyl_open_nullFrontier_indicator (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (V : Set (UnitAddTorus (Fin 2))) (hVopen : IsOpen V)
    (hVfront : torusMeasure (frontier V) = 0) :
    Tendsto
      (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, V.indicator (fun _ => (1 : ℝ)) (kroneckerPt x₀ α k))
      atTop (𝓝 (torusMeasure V).toReal) :=
  CubeRoot6Map.weyl_open_nullFrontier_indicator x₀ α hindep V hVopen hVfront

theorem weyl_open_nullFrontier (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (V : Set (UnitAddTorus (Fin 2))) [DecidablePred (· ∈ V)] (hVopen : IsOpen V)
    (hVfront : torusMeasure (frontier V) = 0) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => kroneckerPt x₀ α k ∈ V)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (torusMeasure V).toReal) :=
  CubeRoot6Map.weyl_open_nullFrontier x₀ α hindep V hVopen hVfront

/-! ### Part 5: Fixed-Length Odd-Run Density Law (27 Theorems) -/

theorem oddDigitInt_odd (d : Fin 4) : Odd (oddDigitInt d) := by
  rw [oddDigitInt_eq]; exact (fin4ToOddDigit d).toInt_odd

theorem oddDigitInt_injective : Function.Injective oddDigitInt := by
  intro a b h
  rw [oddDigitInt_eq, oddDigitInt_eq] at h
  exact fin4ToOddDigit.injective (CubeRoot6Map.OddDigit.toInt_injective h)

theorem cellErr_three_step_identity {t : ℕ} (w : Fin t → Fin 4) (e₀ e₁ : ℝ) (m : ℕ) :
    beta ^ 2 * cellErr w e₀ e₁ m + beta * cellErr w e₀ e₁ (m + 1) + cellErr w e₀ e₁ (m + 2) =
      wordDigit w m := by
  simp only [cellErr_eq, wordDigit_eq]
  exact CubeRoot6Map.cellErr_three_step_identity (wordEquiv t w) e₀ e₁ m

theorem cellErr_affine {t : ℕ} (w : Fin t → Fin 4) (e₀ e₁ : ℝ) (m : ℕ) :
    cellErr w e₀ e₁ m = cellLin m e₀ e₁ + cellErr w 0 0 m := by
  simp only [cellErr_eq, cellLin_eq]
  exact CubeRoot6Map.cellErr_affine (wordEquiv t w) e₀ e₁ m

theorem cellSet_subset_openErrSquare {t : ℕ} (w : Fin t → Fin 4) :
    cellSet w ⊆ openErrSquare := by
  rw [cellSet_eq, openErrSquare_eq]
  exact CubeRoot6Map.cellSet_subset_openErrSquare (wordEquiv t w)

theorem oddRunRegion_subset_openErrSquare (t : ℕ) :
    oddRunRegion t ⊆ openErrSquare := by
  rw [oddRunRegion_eq, openErrSquare_eq]
  exact CubeRoot6Map.oddRunRegion_subset_openErrSquare t

theorem cellSet_eq_three_strips {t : ℕ} (w : Fin t → Fin 4) :
    ∃ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      cellSet w =
        {p : ℝ × ℝ |
          a₀ < p.1 ∧ p.1 < b₀ ∧
          a₁ < p.2 ∧ p.2 < b₁ ∧
          a₂ < beta ^ 2 * p.1 + beta * p.2 ∧ beta ^ 2 * p.1 + beta * p.2 < b₂} := by
  rw [cellSet_eq]
  exact CubeRoot6Map.cellSet_eq_three_strips (wordEquiv t w)

theorem cellSet_isOpen {t : ℕ} (w : Fin t → Fin 4) : IsOpen (cellSet w) := by
  rw [cellSet_eq]; exact CubeRoot6Map.cellSet_isOpen (wordEquiv t w)

theorem cellSet_convex {t : ℕ} (w : Fin t → Fin 4) : Convex ℝ (cellSet w) := by
  rw [cellSet_eq]; exact CubeRoot6Map.cellSet_convex (wordEquiv t w)

theorem oddRunRegion_isOpen (t : ℕ) : IsOpen (oddRunRegion t) := by
  rw [oddRunRegion_eq]; exact CubeRoot6Map.oddRunRegion_isOpen t

theorem cellSet_pairwiseDisjoint (t : ℕ) :
    Pairwise (Function.onFun Disjoint (cellSet (t := t))) := by
  intro w₁ w₂ hne
  rw [Function.onFun, cellSet_eq, cellSet_eq]
  exact CubeRoot6Map.cellSet_pairwiseDisjoint t ((wordEquiv t).injective.ne hne)

theorem oddRunRegion_zero : oddRunRegion 0 = openErrSquare := by
  rw [oddRunRegion_eq, openErrSquare_eq]; exact CubeRoot6Map.oddRunRegion_zero

theorem oddRunArea_zero : oddRunArea 0 = 1 := by
  rw [oddRunArea_eq]; exact CubeRoot6Map.oddRunArea_zero

theorem oddRunArea_pos (t : ℕ) : 0 < oddRunArea t := by
  rw [oddRunArea_eq]; exact CubeRoot6Map.oddRunArea_pos t

theorem oddRunArea_eq_sum_cells (t : ℕ) :
    oddRunArea t = ∑ w : Fin t → Fin 4, (volume (cellSet w)).toReal := by
  rw [oddRunArea_eq, CubeRoot6Map.oddRunArea_eq_sum_cells]
  simp only [cellSet_eq]
  exact (Equiv.sum_comp (wordEquiv t) (fun w => (volume (CubeRoot6Map.cellSet w)).toReal)).symm

theorem volume_frontier_cellSet {t : ℕ} (w : Fin t → Fin 4) :
    volume (frontier (cellSet w)) = 0 := by
  rw [cellSet_eq]; exact CubeRoot6Map.volume_frontier_cellSet (wordEquiv t w)

theorem volume_frontier_oddRunRegion (t : ℕ) :
    volume (frontier (oddRunRegion t)) = 0 := by
  rw [oddRunRegion_eq]; exact CubeRoot6Map.volume_frontier_oddRunRegion t

theorem torusEmbed_continuous : Continuous torusEmbed := CubeRoot6Map.torusEmbed_continuous
theorem torusEmbed_isOpenMap : IsOpenMap torusEmbed := CubeRoot6Map.torusEmbed_isOpenMap
theorem torusEmbed_injOn_closedErrSquare : Set.InjOn torusEmbed closedErrSquare :=
  CubeRoot6Map.torusEmbed_injOn_closedErrSquare

theorem torusMeasure_torusEmbed_image {A : Set (ℝ × ℝ)}
    (hAsub : A ⊆ closedErrSquare) (hAmeas : MeasurableSet A)
    (hVmeas : MeasurableSet (torusEmbed '' A)) :
    torusMeasure (torusEmbed '' A) = ENNReal.ofReal (1 / 4) * volume A :=
  CubeRoot6Map.torusMeasure_torusEmbed_image hAsub hAmeas hVmeas

theorem torusMeasure_frontier_torusEmbed_oddRunRegion (t : ℕ) :
    torusMeasure (frontier (torusEmbed '' oddRunRegion t)) = 0 := by
  rw [oddRunRegion_eq]; exact CubeRoot6Map.torusMeasure_frontier_torusEmbed_oddRunRegion t

theorem kroneckerPt_odd_zero (k : ℕ) :
    kroneckerPt oddStartX0 betaVec k 0 = ((((2 * k + 1 : ℕ) : ℝ) * beta / 2 : ℝ) : UnitAddCircle) :=
  CubeRoot6Map.kroneckerPt_odd_zero k

theorem kroneckerPt_odd_one (k : ℕ) :
    kroneckerPt oddStartX0 betaVec k 1 = ((((2 * k + 1 : ℕ) : ℝ) * beta ^ 2 / 2 : ℝ) : UnitAddCircle) :=
  CubeRoot6Map.kroneckerPt_odd_one k

theorem hasOddRun_iff_err_mem_oddRunRegion {n t : ℕ} (hn : 1 ≤ n) (h3 : HasOddRun n 3) :
    HasOddRun n (t + 3) ↔ (err n, err (T n)) ∈ oddRunRegion t := by
  rw [hasOddRun_eq] at h3 ⊢
  rw [err_eq, T_eq, err_eq, oddRunRegion_eq]
  exact CubeRoot6Map.hasOddRun_iff_err_mem_oddRunRegion hn h3

theorem hasOddRun_iff_mem_torusEmbed (k t : ℕ) :
    HasOddRun (2 * k + 1) (t + 3) ↔
      kroneckerPt oddStartX0 betaVec k ∈ torusEmbed '' oddRunRegion t := by
  rw [hasOddRun_eq, oddRunRegion_eq]
  exact CubeRoot6Map.hasOddRun_iff_mem_torusEmbed k t

theorem odd_run_density_law (r : ℕ) (hr : 3 ≤ r) :
    open Classical in
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) r)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (oddRunArea (r - 3) / 4)) := by
  rw [oddRunArea_eq]
  refine Filter.Tendsto.congr (fun N => ?_) (CubeRoot6Map.odd_run_density_law r hr)
  exact congr_arg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ)) (by ext k; simp [hasOddRun_eq])

theorem odd_run_density_three :
    open Classical in
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) 3)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  simpa [oddRunArea_zero] using odd_run_density_law 3 le_rfl

/-! ### Part 6: Worked Examples, Minimality Witnesses, and Mutation Controls (15 Theorems) -/

theorem T_odd_eq_of_cube {n m : ℕ} (hmod : n % 2 = 1) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : (2 * m - 1) ^ 3 < 48 * n ^ 3) (hhi : 48 * n ^ 3 < (2 * m + 1) ^ 3) :
    T n = m := by
  rw [T_eq]; exact CubeRoot6Map.T_odd_eq_of_cube hmod hn hm hlo hhi

theorem T_table_1_to_20 :
    [T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, T 9, T 10,
     T 11, T 12, T 13, T 14, T 15, T 16, T 17, T 18, T 19, T 20] =
    [2, 1, 5, 2, 9, 3, 13, 4, 16, 5, 20, 6, 24, 7, 27, 8, 31, 9, 35, 10] := by
  rw [T_eq_fun]; exact CubeRoot6Map.T_table_1_to_20

theorem orbit_start_3 :
    [T^[0] 3, T^[1] 3, T^[2] 3, T^[3] 3, T^[4] 3, T^[5] 3, T^[6] 3, T^[7] 3] =
      [3, 5, 9, 16, 8, 4, 2, 1] ∧
    ReachesOne 3 ∧
    (T^[6] 3 < 3 ∧ ∀ k : ℕ, 1 ≤ k → k < 6 → 3 ≤ T^[k] 3) ∧
    (∀ k : ℕ, k ≤ 7 → T^[k] 3 ≤ 16) := by
  rw [reachesOne_eq, T_eq_fun]; exact CubeRoot6Map.orbit_start_3

theorem orbit_start_15_prefix :
    [T^[0] 15, T^[1] 15, T^[2] 15, T^[3] 15, T^[4] 15, T^[5] 15,
     T^[6] 15, T^[7] 15, T^[8] 15, T^[9] 15, T^[10] 15, T^[11] 15] =
      [15, 27, 49, 89, 162, 81, 147, 267, 485, 881, 1601, 2909] ∧
    (T^[3] 15 : ℤ) - 6 * 15 = -1 := by
  rw [T_eq_fun]; exact CubeRoot6Map.orbit_start_15_prefix

theorem orbit_start_27_tripling :
    [T^[0] 27, T^[1] 27, T^[2] 27, T^[3] 27, T^[4] 27] = [27, 49, 89, 162, 81] ∧
    IsTriplingBlock 27 ∧ T^[3] 27 = 6 * 27 ∧ T^[4] 27 = 3 * 27 := by
  rw [isTriplingBlock_eq, T_eq_fun]; exact CubeRoot6Map.orbit_start_27_tripling

theorem orbit_start_51_pos_one :
    [T^[0] 51, T^[1] 51, T^[2] 51, T^[3] 51] = [51, 93, 169, 307] ∧
    (T^[3] 51 : ℤ) - 6 * 51 = 1 := by
  rw [T_eq_fun]; exact CubeRoot6Map.orbit_start_51_pos_one

theorem orbit_start_93_double_tripling :
    [T^[0] 93, T^[1] 93, T^[2] 93, T^[3] 93, T^[4] 93,
     T^[5] 93, T^[6] 93, T^[7] 93, T^[8] 93] =
      [93, 169, 307, 558, 279, 507, 921, 1674, 837] ∧
    ExecutesTriplingPasses 93 2 ∧ T^[4] 93 = 3 * 93 ∧ T^[8] 93 = 9 * 93 := by
  rw [executesTriplingPasses_eq, T_eq_fun]; exact CubeRoot6Map.orbit_start_93_double_tripling

theorem smallest_neg_one_block_15 :
    (Odd 15 ∧ Odd (T 15) ∧ Odd (T^[2] 15) ∧ (T^[3] 15 : ℤ) = 6 * 15 - 1) ∧
    ∀ n : ℕ, Odd n → n < 15 → ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) - 1) := by
  rw [T_eq_fun]; exact CubeRoot6Map.smallest_neg_one_block_15

theorem smallest_triplingBlock_27 :
    IsTriplingBlock 27 ∧ ∀ n : ℕ, Odd n → n < 27 → ¬ IsTriplingBlock n := by
  simp only [isTriplingBlock_eq]; exact CubeRoot6Map.smallest_triplingBlock_27

theorem smallest_pos_one_block_51 :
    (Odd 51 ∧ Odd (T 51) ∧ Odd (T^[2] 51) ∧ (T^[3] 51 : ℤ) = 6 * 51 + 1) ∧
    ∀ n : ℕ, Odd n → n < 51 → ¬ (Odd (T n) ∧ Odd (T^[2] n) ∧ (T^[3] n : ℤ) = 6 * (n : ℤ) + 1) := by
  rw [T_eq_fun]; exact CubeRoot6Map.smallest_pos_one_block_51

theorem smallest_double_triplingPass_93 :
    ExecutesTriplingPasses 93 2 ∧ ∀ n : ℕ, Odd n → n < 93 → ¬ ExecutesTriplingPasses n 2 := by
  simp only [executesTriplingPasses_eq]; exact CubeRoot6Map.smallest_double_triplingPass_93

theorem mutation_control_1_floor_cycles :
    T_floor 1 = 1 ∧ T_floor^[24] 11 = 11 := by
  rw [T_floor_eq_fun]; exact CubeRoot6Map.mutation_control_1_floor_cycles

theorem floor_cycle_11_least_period_24 :
    T_floor^[24] 11 = 11 ∧ ∀ k : ℕ, 1 ≤ k → k < 24 → T_floor^[k] 11 ≠ 11 := by
  rw [T_floor_eq_fun]; exact CubeRoot6Map.floor_cycle_11_least_period_24

theorem mutation_control_2_ceil_cycles :
    (T_ceil 3 = 6 ∧ T_ceil 6 = 3) ∧ (T_ceil 5 = 10 ∧ T_ceil 10 = 5) := by
  rw [T_ceil_eq_fun]; exact CubeRoot6Map.mutation_control_2_ceil_cycles

theorem mutation_control_3_cube_bracket :
    T 3 = 5 ∧ T 3 ≠ 6 ∧ ¬ ((2 * 6 - 1) ^ 3 < 48 * 3 ^ 3 ∧ 48 * 3 ^ 3 < (2 * 6 + 1) ^ 3) := by
  rw [T_eq_fun]; exact CubeRoot6Map.mutation_control_3_cube_bracket

theorem mutation_control_4_offset_pos_three :
    Odd 4831 ∧ Odd (T 4831) ∧ Odd (T^[2] 4831) ∧
    T^[3] 4831 = 28989 ∧ (T^[3] 4831 : ℤ) - 6 * 4831 = 3 := by
  rw [T_eq_fun]; exact CubeRoot6Map.mutation_control_4_offset_pos_three

/-! ### Part 7: Headline Alignment Bundles (7 Theorems) -/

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
    fun m hm => T_odd_eq_iff_cube hodd hn hm, ?_, ?_⟩
  · rw [T_odd hodd, oddStep, icbrt]
  · rw [T_odd hodd, oddStep]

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
  simp only [err_eq, isTriplingBlock_eq, executesTriplingPasses_eq, T_eq_fun]
  exact CubeRoot6Map.paper_thm2_hidden_3n

theorem paper_prop3_easy_descents :
    ∀ n : ℕ, Odd n → 3 ≤ n →
      (Even (T n) → T^[2] n < n) ∧
      (Odd (T n) → 4 ∣ T^[2] n → T^[4] n < n) := by
  rw [T_eq_fun]; exact CubeRoot6Map.paper_prop3_easy_descents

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
  exact ⟨NontrivialCycle_m_odd C, NontrivialCycle_three_le_m C, NontrivialCycle_a_pos C,
    NontrivialCycle_b_pos C, NontrivialCycle_a_add_b C,
    mul_log_beta_ne_mul_log_two (NontrivialCycle_a_pos C),
    cycle_min_lt_bound C,
    fun S hS hsweep => cycle_diff_lt_of_sweep C S hS hsweep,
    fun hfar => cycle_non_nearest_bound C hfar⟩

theorem paper_thm5_odd_run_density :
    open Classical in
    oddRunArea 0 = 1 ∧
    oddRunRegion 0 = openErrSquare ∧
    (∀ t : ℕ,
      0 < oddRunArea t ∧
      oddRunRegion t ⊆ openErrSquare ∧
      oddRunArea t = ∑ w : Fin t → Fin 4, (volume (cellSet w)).toReal ∧
      Pairwise (Function.onFun Disjoint (cellSet (t := t))) ∧
      ∀ w : Fin t → Fin 4,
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
  refine ⟨oddRunArea_zero, oddRunRegion_zero, fun t =>
    ⟨oddRunArea_pos t, oddRunRegion_subset_openErrSquare t, oddRunArea_eq_sum_cells t,
      cellSet_pairwiseDisjoint t, fun w =>
        ⟨cellSet_isOpen w, cellSet_convex w, cellSet_subset_openErrSquare w,
          cellSet_eq_three_strips w⟩⟩,
    odd_run_density_law, odd_run_density_three⟩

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
      (IsEmpty NontrivialCycle ∧ ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B)) :=
  ⟨T_table_1_to_20, orbit_start_3,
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

theorem paper_prop7_committed_sweep
    (hsweep : ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ 3621000001 → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n) :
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

end CubeRoot6MapChallenge
