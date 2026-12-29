/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Palomar Challenge: The Cube-Root-of-6 Map (7 Headline Theorems)

Self-contained Lean 4.35 + Mathlib specification of the cube-root-of-6 map
`T(n) = n / 2` (even `n`), `T(n) = round (n * 6^(1/3))` (odd `n`), comparing all
7 Lean-proved headline results:
1. `paper_prop1_cube_criterion` — exact integer cube-root rounding criterion;
2. `paper_thm2_hidden_3n` — three-odd-step offset `6n + d` (`d ∈ {-3..3}`) and no infinite `3n` channel;
3. `paper_prop3_easy_descents` — two- and four-step descent classes;
4. `paper_thm4_cycle_bound` — cycle-length lower-bound inequality in `|a log β - b log 2|`;
5. `paper_thm5_odd_run_density` — convex polygon cells (at most 6 sides) and the limiting proportion
   `p_{r-3} / 4` of positive odd starts with at least `r` initial odd terms for each fixed integer `r ≥ 3`;
6. `paper_prop6_kernel_checks` — worked orbits, minimality, cycle floors (`L < 266,345`), negative controls, and conjecture equivalence;
7. `paper_prop7_committed_sweep` — pure-kernel deduction of `L ≥ 266,345` from `OddSweepUpTo3621000001`.
-/

@[expose] public section

namespace CubeRoot6Map

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ### Core Definitions -/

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

/-- Exact odd step of the cube-root-of-6 map: `m = ⌊(⌊(48 n^3)^(1/3)⌋ + 1) / 2⌋`. -/
def oddStep (n : ℕ) : ℕ :=
  (icbrt (48 * n ^ 3) + 1) / 2

/-- On natural numbers, `T` halves even inputs and rounds `n * 6^(1/3)` to the nearest integer for odd inputs. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else oddStep n

/-- Floor sibling `n ↦ ⌊n * 6^(1/3)⌋` on odd natural numbers. -/
def T_floor (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else icbrt (6 * n ^ 3)

/-- Ceiling sibling `n ↦ ⌈n * 6^(1/3)⌉` on odd natural numbers. -/
def T_ceil (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else icbrt (6 * n ^ 3) + 1

/-- The cube root of `6`: `β = 6^(1/3)`. -/
noncomputable def beta : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3)

/-- Signed rounding error `e(n) = T(n) - β n`. -/
noncomputable def err (n : ℕ) : ℝ :=
  (T n : ℝ) - beta * (n : ℝ)

/-- Predicate expressing that the orbit of `n` eventually reaches `1`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- Open global convergence conjecture: every positive integer reaches `1`. -/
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

end NontrivialCycle

/-- `HasOddRun n r` holds when `n, T n, ..., T^[r - 1] n` are all odd. -/
def HasOddRun (n r : ℕ) : Prop :=
  ∀ i : ℕ, i < r → Odd (T^[i] n)

instance decidableHasOddRun (n r : ℕ) : Decidable (HasOddRun n r) :=
  decidable_of_iff (∀ i : Fin r, T^[i.val] n % 2 = 1)
    ⟨fun h i hi => Nat.odd_iff.mpr (h ⟨i, hi⟩), fun h i => Nat.odd_iff.mp (h i.val i.isLt)⟩

/-- The four odd three-step offsets `{-3, -1, +1, +3}`. -/
inductive OddDigit : Type
  | neg3
  | neg1
  | pos1
  | pos3
  deriving DecidableEq, Repr

namespace OddDigit

/-- Integer value of an `OddDigit` in `{-3, -1, 1, 3}`. -/
def toInt : OddDigit → ℤ
  | neg3 => -3
  | neg1 => -1
  | pos1 => 1
  | pos3 => 3

instance : Fintype OddDigit where
  elems := {neg3, neg1, pos1, pos3}
  complete := fun x => match x with
    | neg3 => Finset.mem_insert_self neg3 _
    | neg1 => Finset.mem_insert_of_mem (Finset.mem_insert_self neg1 _)
    | pos1 => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self pos1 _))
    | pos3 => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self pos3)))

end OddDigit

/-- Real digit value at index `j` of a finite odd word `w : Fin t → OddDigit`. -/
def wordDigit {t : ℕ} (w : Fin t → OddDigit) (j : ℕ) : ℝ :=
  if h : j < t then ((w ⟨j, h⟩).toInt : ℝ) else 0

/-- Linear error recursion along an odd-digit word `w : Fin t → OddDigit`. -/
noncomputable def cellErr {t : ℕ} (w : Fin t → OddDigit) (e₀ e₁ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | 1 => e₁
  | 2 => wordDigit w 0 - beta ^ 2 * e₀ - beta * e₁
  | m + 3 => 6 * cellErr w e₀ e₁ m + wordDigit w (m + 1) - beta * wordDigit w m

/-- The open cell `C_w ⊆ (-1/2, 1/2)^2` realizing the odd-digit word `w`. -/
def cellSet {t : ℕ} (w : Fin t → OddDigit) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ m : ℕ, m < t + 2 → |cellErr w p.1 p.2 m| < 1 / 2}

/-- The union `U_t = ⋃ w, C_w ⊆ (-1/2, 1/2)^2` of all odd-run cells of word length `t`. -/
def oddRunRegion (t : ℕ) : Set (ℝ × ℝ) :=
  ⋃ w : Fin t → OddDigit, cellSet w

/-- The Euclidean area `p_t = Area(U_t)` appearing in Theorem 5. -/
noncomputable def oddRunArea (t : ℕ) : ℝ :=
  (volume (oddRunRegion t)).toReal

/-- Open unit error square `(-1/2, 1/2)^2`. -/
def openErrSquare : Set (ℝ × ℝ) :=
  Set.Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)

/-- Open cycle-freeness conjecture: `T` admits no nontrivial periodic orbit outside `{1, 2}`. -/
def NoNontrivialCycle : Prop :=
  IsEmpty NontrivialCycle

/-- Atomic external compute-scale sweep hypothesis: every odd integer `3 ≤ n ≤ 3,621,000,001`
drops strictly below itself in finitely many steps of `T`. -/
def OddSweepUpTo3621000001 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → n ≤ 3621000001 → ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n

/-! ### Compared Headline Theorem Statements -/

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
  sorry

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
  sorry

theorem paper_prop3_easy_descents :
    ∀ n : ℕ, Odd n → 3 ≤ n →
      (Even (T n) → T^[2] n < n) ∧
      (Odd (T n) → 4 ∣ T^[2] n → T^[4] n < n) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end CubeRoot6Map
