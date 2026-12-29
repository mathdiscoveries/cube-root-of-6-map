/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubeRoot6Map.Defs
public import CubeRoot6Map.Hidden3n
public import CubeRoot6Map.WeylTorus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Fixed-Length Odd-Run Density Law (Theorem 5)

Formalizes **Theorem 5 (`thm:odd-run-density`)** of Draft 1 unconditionally in pure-kernel Lean 4:

For an odd integer `n ≥ 1`, let `HasOddRun n r` mean that `n, T n, ..., T^[r - 1] n` are all odd
(corresponding to `run(n) ≥ r` in Draft 1). Then for every fixed integer `r ≥ 3`, setting
`t = r - 3`:

1. **Error recursion & odd-digit cells (`cellSet`):** Along an odd run of length `t + 3`, the
   three-odd-step offsets `d_j = T^[j + 3] n - 6 · T^[j] n` form a word `w : Fin t → OddDigit`
   over `{-3, -1, 1, 3}`, and the rounding errors satisfy `e_{j+3} = 6 e_j + d_{j+1} - β d_j`.
2. **Convex polygons with at most 6 sides:** Each word `w : Fin t → OddDigit` carves out an open
   convex cell `cellSet w ⊆ (-1/2, 1/2)^2` equal to the intersection of three open strips
   in distinct directions, each bounded by parallel lines (with respective normals
   `(1, 0)`, `(0, 1)`, `(β^2, β)`), hence either empty or a
   convex polygon with at most 6 sides. Distinct words produce pairwise disjoint cells, and every
   cell (and hence their finite union `oddRunRegion t = ⋃ w, cellSet w`) has Lebesgue-null
   frontier. For `t = 0`, `oddRunRegion 0 = (-1/2, 1/2)^2` has Euclidean area `p_0 = 1`.
3. **Area scaling on the error square and 2D Weyl equidistribution.** The smooth map
   `torusEmbed : (e₀, e₁) ↦ ((1 - e₀)/2, (1 - β e₀ - e₁)/2) mod ℤ^2` maps `[-1/2, 1/2]^2`
   injectively into `UnitAddTorus (Fin 2)` and scales area by `1/4` on measurable subsets of
   this square with measurable images. It sends open sets to open sets, gives the image of
   `oddRunRegion t` a null frontier, and identifies `HasOddRun (2 k + 1) (t + 3)` with
   `kroneckerPt oddStartX0 betaVec k ∈ torusEmbed '' oddRunRegion t`.
4. **Main Density Law (`odd_run_density_law`):** Combining `weyl_open_nullFrontier_indicator` with
   `linIndep_one_beta_betaSq` proves that for every fixed `r ≥ 3`, the proportion of the first
   `N` positive odd starts with `run(n) ≥ r` tends to `p_{r - 3} / 4` (in particular `1 / 4` for `r = 3`).
-/

@[expose] public section

namespace CubeRoot6Map

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ## Section 1: Consecutive Odd Runs and Odd-Digit Words -/

/-- `HasOddRun n r` holds when `n, T n, ..., T^[r - 1] n` are all odd (`run(n) ≥ r`). -/
def HasOddRun (n r : ℕ) : Prop :=
  ∀ i : ℕ, i < r → Odd (T^[i] n)

instance decidableHasOddRun (n r : ℕ) : Decidable (HasOddRun n r) :=
  decidable_of_iff (∀ i : Fin r, T^[i.val] n % 2 = 1)
    ⟨fun h i hi => Nat.odd_iff.mpr (h ⟨i, hi⟩), fun h i => Nat.odd_iff.mp (h i.val i.isLt)⟩

/-- The four odd three-step offsets `{-3, -1, +1, +3}` from Theorem 2. -/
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

theorem toInt_odd (d : OddDigit) : Odd d.toInt := by
  cases d with
  | neg3 => exact ⟨-2, by decide⟩
  | neg1 => exact ⟨-1, by decide⟩
  | pos1 => exact ⟨0, by decide⟩
  | pos3 => exact ⟨1, by decide⟩

theorem toInt_injective : Function.Injective toInt := by
  intro a b h
  cases a <;> cases b <;> simp [toInt] at h ⊢

theorem exists_of_odd_abs_le_three {d : ℤ} (hodd : Odd d) (habs : |d| ≤ 3) :
    ∃ x : OddDigit, x.toInt = d := by
  have hb := abs_le.mp habs
  rcases hodd with ⟨k, rfl⟩
  have hk : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨neg3, rfl⟩
  · exact ⟨neg1, rfl⟩
  · exact ⟨pos1, rfl⟩
  · exact ⟨pos3, rfl⟩

instance : Fintype OddDigit where
  elems := {neg3, neg1, pos1, pos3}
  complete := fun x => match x with
    | neg3 => Finset.mem_insert_self neg3 _
    | neg1 => Finset.mem_insert_of_mem (Finset.mem_insert_self neg1 _)
    | pos1 => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self pos1 _))
    | pos3 => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self pos3)))

end OddDigit

/-- Real digit value at index `j` of a finite odd word `w : Fin t → OddDigit` (zero beyond `t`). -/
def wordDigit {t : ℕ} (w : Fin t → OddDigit) (j : ℕ) : ℝ :=
  if h : j < t then ((w ⟨j, h⟩).toInt : ℝ) else 0

/-- Linear error recursion along an odd-digit word `w : Fin t → OddDigit`:
* `e_0 = e₀`, `e_1 = e₁`,
* `e_2 = d_0 - β^2 e₀ - β e₁`,
* `e_{m+3} = 6 e_m + d_{m+1} - β d_m`. -/
noncomputable def cellErr {t : ℕ} (w : Fin t → OddDigit) (e₀ e₁ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | 1 => e₁
  | 2 => wordDigit w 0 - beta ^ 2 * e₀ - beta * e₁
  | m + 3 => 6 * cellErr w e₀ e₁ m + wordDigit w (m + 1) - beta * wordDigit w m

/-- Homogeneous linear part of `cellErr w e₀ e₁ m`, with the form selected by `m mod 3`
and scaled by `6 ^ (m / 3)`. -/
noncomputable def cellLin (m : ℕ) (e₀ e₁ : ℝ) : ℝ :=
  match m % 3 with
  | 0 => (6 : ℝ) ^ (m / 3) * e₀
  | 1 => (6 : ℝ) ^ (m / 3) * e₁
  | _ => (6 : ℝ) ^ (m / 3) * (-(beta ^ 2 * e₀ + beta * e₁))

/-- Exact three-step linear identity for `cellErr`:
`β^2 e_m + β e_{m+1} + e_{m+2} = d_m` for every `m : ℕ`. -/
theorem cellErr_three_step_identity {t : ℕ} (w : Fin t → OddDigit) (e₀ e₁ : ℝ) (m : ℕ) :
    beta ^ 2 * cellErr w e₀ e₁ m + beta * cellErr w e₀ e₁ (m + 1) + cellErr w e₀ e₁ (m + 2) =
      wordDigit w m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp only [cellErr]
      ring
    | 1 =>
      simp only [cellErr]
      have hc := beta_cube
      calc
        beta ^ 2 * e₁ + beta * (wordDigit w 0 - beta ^ 2 * e₀ - beta * e₁) +
            (6 * e₀ + wordDigit w 1 - beta * wordDigit w 0)
            = (6 - beta ^ 3) * e₀ + wordDigit w 1 := by ring
        _ = wordDigit w 1 := by rw [hc]; ring
    | 2 =>
      simp only [cellErr]
      have hc := beta_cube
      calc
        beta ^ 2 * (wordDigit w 0 - beta ^ 2 * e₀ - beta * e₁) +
            beta * (6 * e₀ + wordDigit w 1 - beta * wordDigit w 0) +
            (6 * e₁ + wordDigit w 2 - beta * wordDigit w 1)
            = (6 - beta ^ 3) * beta * e₀ + (6 - beta ^ 3) * e₁ + wordDigit w 2 := by ring
        _ = wordDigit w 2 := by rw [hc]; ring
    | k + 3 =>
      have hk := ih k (by omega)
      simp only [cellErr]
      have hc := beta_cube
      calc
        beta ^ 2 * (6 * cellErr w e₀ e₁ k + wordDigit w (k + 1) - beta * wordDigit w k) +
            beta * (6 * cellErr w e₀ e₁ (k + 1) + wordDigit w (k + 2) - beta * wordDigit w (k + 1)) +
            (6 * cellErr w e₀ e₁ (k + 2) + wordDigit w (k + 3) - beta * wordDigit w (k + 2))
            = 6 * (beta ^ 2 * cellErr w e₀ e₁ k + beta * cellErr w e₀ e₁ (k + 1) +
                cellErr w e₀ e₁ (k + 2)) - beta ^ 3 * wordDigit w k + wordDigit w (k + 3) := by ring
        _ = 6 * wordDigit w k - 6 * wordDigit w k + wordDigit w (k + 3) := by rw [hk, hc]
        _ = wordDigit w (k + 3) := by ring

/-- Affine decomposition `cellErr w e₀ e₁ m = cellLin m e₀ e₁ + cellErr w 0 0 m`. -/
theorem cellErr_affine {t : ℕ} (w : Fin t → OddDigit) (e₀ e₁ : ℝ) (m : ℕ) :
    cellErr w e₀ e₁ m = cellLin m e₀ e₁ + cellErr w 0 0 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [cellErr, cellLin]
    | 1 => simp [cellErr, cellLin]
    | 2 =>
      simp only [cellErr, cellLin]
      ring
    | k + 3 =>
      have hk := ih k (by omega)
      simp only [cellErr]
      rw [hk]
      have hlin : 6 * cellLin k e₀ e₁ = cellLin (k + 3) e₀ e₁ := by
        unfold cellLin
        have hmod : (k + 3) % 3 = k % 3 := by omega
        have hdiv : (k + 3) / 3 = k / 3 + 1 := by omega
        rw [hmod, hdiv]
        split <;> rw [pow_succ] <;> ring
      linarith

/-! ## Section 2: Convex Polygon Cells (At Most 6 Sides) and Null Frontier -/

/-- The open cell `C_w ⊆ (-1/2, 1/2)^2` of initial rounding-error pairs `(e₀, e₁)` realizing
the odd-digit word `w : Fin t → OddDigit`. -/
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

/-- Closed unit error square `[-1/2, 1/2]^2`. -/
def closedErrSquare : Set (ℝ × ℝ) :=
  Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-(1 / 2) : ℝ) (1 / 2)

theorem cellSet_subset_openErrSquare {t : ℕ} (w : Fin t → OddDigit) :
    cellSet w ⊆ openErrSquare := by
  intro p hp
  have h0 := abs_lt.mp (hp 0 (by omega))
  have h1 := abs_lt.mp (hp 1 (by omega))
  simp only [cellErr] at h0 h1
  exact ⟨h0, h1⟩

theorem oddRunRegion_subset_openErrSquare (t : ℕ) :
    oddRunRegion t ⊆ openErrSquare :=
  Set.iUnion_subset fun w => cellSet_subset_openErrSquare w

/-- Every cell `cellSet w` is the intersection of three open strips in distinct directions,
each bounded by parallel lines. Their respective normals are `(1, 0)`, `(0, 1)`, and `(β^2, β)`,
so the cell is either empty or a convex polygon with at most 6 sides. -/
theorem cellSet_eq_three_strips {t : ℕ} (w : Fin t → OddDigit) :
    ∃ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      cellSet w =
        {p : ℝ × ℝ |
          a₀ < p.1 ∧ p.1 < b₀ ∧
          a₁ < p.2 ∧ p.2 < b₁ ∧
          a₂ < beta ^ 2 * p.1 + beta * p.2 ∧ beta ^ 2 * p.1 + beta * p.2 < b₂} := by
  let c : ℕ → ℝ := fun m => cellErr w 0 0 m
  let lo0 (m : ℕ) : ℝ := (-(1 / 2 : ℝ) - c m) / (6 : ℝ) ^ (m / 3)
  let hi0 (m : ℕ) : ℝ := (1 / 2 - c m) / (6 : ℝ) ^ (m / 3)
  let lo2 (m : ℕ) : ℝ := (c m - 1 / 2) / (6 : ℝ) ^ (m / 3)
  let hi2 (m : ℕ) : ℝ := (c m + 1 / 2) / (6 : ℝ) ^ (m / 3)
  let S0 : Finset ℕ := (Finset.range (t + 2)).filter (fun m => m % 3 = 0)
  let S1 : Finset ℕ := (Finset.range (t + 2)).filter (fun m => m % 3 = 1)
  let S2 : Finset ℕ := (Finset.range (t + 2)).filter (fun m => m % 3 = 2)
  have hS0 : S0.Nonempty := ⟨0, by simp [S0]⟩
  have hS1 : S1.Nonempty := ⟨1, by simp [S1]⟩
  let a₀ : ℝ := S0.sup' hS0 lo0
  let b₀ : ℝ := S0.inf' hS0 hi0
  let a₁ : ℝ := S1.sup' hS1 lo0
  let b₁ : ℝ := S1.inf' hS1 hi0
  -- For residue class 2, intersect with the redundant strip (-4, 4) (valid on (-1/2, 1/2)^2)
  let a₂ : ℝ := if h : S2.Nonempty then max (-4) (S2.sup' h lo2) else -4
  let b₂ : ℝ := if h : S2.Nonempty then min 4 (S2.inf' h hi2) else 4
  refine ⟨a₀, b₀, a₁, b₁, a₂, b₂, ?_⟩
  ext p
  have h6pos : ∀ m : ℕ, (0 : ℝ) < (6 : ℝ) ^ (m / 3) := fun m => by positivity
  have hiff0 : ∀ m : ℕ, m % 3 = 0 →
      (|cellErr w p.1 p.2 m| < 1 / 2 ↔ lo0 m < p.1 ∧ p.1 < hi0 m) := by
    intro m hm
    rw [cellErr_affine, cellLin, hm, abs_lt]
    have hp := h6pos m
    simp only [lo0, hi0, c, div_lt_iff₀ hp, lt_div_iff₀ hp]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hiff1 : ∀ m : ℕ, m % 3 = 1 →
      (|cellErr w p.1 p.2 m| < 1 / 2 ↔ lo0 m < p.2 ∧ p.2 < hi0 m) := by
    intro m hm
    rw [cellErr_affine, cellLin, hm, abs_lt]
    have hp := h6pos m
    simp only [lo0, hi0, c, div_lt_iff₀ hp, lt_div_iff₀ hp]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hiff2 : ∀ m : ℕ, m % 3 = 2 →
      (|cellErr w p.1 p.2 m| < 1 / 2 ↔
        lo2 m < beta ^ 2 * p.1 + beta * p.2 ∧ beta ^ 2 * p.1 + beta * p.2 < hi2 m) := by
    intro m hm
    rw [cellErr_affine, cellLin, hm, abs_lt]
    have hp := h6pos m
    simp only [lo2, hi2, c, div_lt_iff₀ hp, lt_div_iff₀ hp]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hredundant : |p.1| < 1 / 2 → |p.2| < 1 / 2 →
      -4 < beta ^ 2 * p.1 + beta * p.2 ∧ beta ^ 2 * p.1 + beta * p.2 < 4 := by
    intro h1 h2
    have hb0 := beta_pos
    have hb1 := beta_lt_two
    have habs : |beta ^ 2 * p.1 + beta * p.2| < 4 := by
      calc
        |beta ^ 2 * p.1 + beta * p.2|
            ≤ |beta ^ 2 * p.1| + |beta * p.2| := abs_add_le _ _
        _ = beta ^ 2 * |p.1| + beta * |p.2| := by
              rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hb0), abs_of_pos hb0]
        _ < 4 := by nlinarith
    exact abs_lt.mp habs
  constructor
  · intro hp
    have h0mem : ∀ m ∈ S0, lo0 m < p.1 ∧ p.1 < hi0 m := by
      intro m hm
      simp only [S0, Finset.mem_filter, Finset.mem_range] at hm
      exact (hiff0 m hm.2).mp (hp m hm.1)
    have h1mem : ∀ m ∈ S1, lo0 m < p.2 ∧ p.2 < hi0 m := by
      intro m hm
      simp only [S1, Finset.mem_filter, Finset.mem_range] at hm
      exact (hiff1 m hm.2).mp (hp m hm.1)
    have h2mem : ∀ m ∈ S2, lo2 m < beta ^ 2 * p.1 + beta * p.2 ∧
        beta ^ 2 * p.1 + beta * p.2 < hi2 m := by
      intro m hm
      simp only [S2, Finset.mem_filter, Finset.mem_range] at hm
      exact (hiff2 m hm.2).mp (hp m hm.1)
    have hred := hredundant (by simpa [cellErr] using hp 0 (by omega))
      (by simpa [cellErr] using hp 1 (by omega))
    refine ⟨(Finset.sup'_lt_iff hS0).mpr (fun m hm => (h0mem m hm).1),
      (Finset.lt_inf'_iff hS0).mpr (fun m hm => (h0mem m hm).2),
      (Finset.sup'_lt_iff hS1).mpr (fun m hm => (h1mem m hm).1),
      (Finset.lt_inf'_iff hS1).mpr (fun m hm => (h1mem m hm).2), ?_, ?_⟩
    · dsimp only [a₂]
      split_ifs with h
      · exact max_lt hred.1 ((Finset.sup'_lt_iff h).mpr fun m hm => (h2mem m hm).1)
      · exact hred.1
    · dsimp only [b₂]
      split_ifs with h
      · exact lt_min hred.2 ((Finset.lt_inf'_iff h).mpr fun m hm => (h2mem m hm).2)
      · exact hred.2
  · rintro ⟨ha0, hb0, ha1, hb1, ha2, hb2⟩ m hm
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hmem : m ∈ S0 := by simp [S0, hm, h0]
      exact (hiff0 m h0).mpr ⟨(Finset.sup'_lt_iff hS0).mp ha0 m hmem,
        (Finset.lt_inf'_iff hS0).mp hb0 m hmem⟩
    · have hmem : m ∈ S1 := by simp [S1, hm, h1]
      exact (hiff1 m h1).mpr ⟨(Finset.sup'_lt_iff hS1).mp ha1 m hmem,
        (Finset.lt_inf'_iff hS1).mp hb1 m hmem⟩
    · have hmem : m ∈ S2 := by simp [S2, hm, h2]
      have hS2 : S2.Nonempty := ⟨m, hmem⟩
      simp only [a₂, b₂, hS2, ↓reduceDIte] at ha2 hb2
      exact (hiff2 m h2).mpr
        ⟨(Finset.sup'_lt_iff hS2).mp (max_lt_iff.mp ha2).2 m hmem,
         (Finset.lt_inf'_iff hS2).mp (lt_min_iff.mp hb2).2 m hmem⟩

theorem cellSet_isOpen {t : ℕ} (w : Fin t → OddDigit) : IsOpen (cellSet w) := by
  obtain ⟨a₀, b₀, a₁, b₁, a₂, b₂, heq⟩ := cellSet_eq_three_strips w
  rw [heq]
  have h1 : IsOpen {p : ℝ × ℝ | a₀ < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < b₀} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | a₁ < p.2} := isOpen_lt continuous_const continuous_snd
  have h4 : IsOpen {p : ℝ × ℝ | p.2 < b₁} := isOpen_lt continuous_snd continuous_const
  have hlin : Continuous (fun p : ℝ × ℝ => beta ^ 2 * p.1 + beta * p.2) := by fun_prop
  have h5 : IsOpen {p : ℝ × ℝ | a₂ < beta ^ 2 * p.1 + beta * p.2} := isOpen_lt continuous_const hlin
  have h6 : IsOpen {p : ℝ × ℝ | beta ^ 2 * p.1 + beta * p.2 < b₂} := isOpen_lt hlin continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem cellSet_convex {t : ℕ} (w : Fin t → OddDigit) : Convex ℝ (cellSet w) := by
  obtain ⟨a₀, b₀, a₁, b₁, a₂, b₂, heq⟩ := cellSet_eq_three_strips w
  rw [heq]
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  have hcomb_gt : ∀ c x' y' : ℝ, c < x' → c < y' → c < u * x' + v * y' := by
    intro c x' y' hx' hy'
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      rw [hu0, hv1]; linarith
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have h1 : u * c < u * x' := mul_lt_mul_of_pos_left hx' hup
      have h2 : v * c ≤ v * y' := mul_le_mul_of_nonneg_left hy'.le hv
      have h3 : c = u * c + v * c := by linear_combination -c * huv
      linarith
  have hcomb_lt : ∀ c x' y' : ℝ, x' < c → y' < c → u * x' + v * y' < c := by
    intro c x' y' hx' hy'
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      rw [hu0, hv1]; linarith
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have h1 : u * x' < u * c := mul_lt_mul_of_pos_left hx' hup
      have h2 : v * y' ≤ v * c := mul_le_mul_of_nonneg_left hy'.le hv
      have h3 : c = u * c + v * c := by linear_combination -c * huv
      linarith
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨hcomb_gt a₀ x.1 y.1 hx1 hy1, hcomb_lt b₀ x.1 y.1 hx2 hy2,
    hcomb_gt a₁ x.2 y.2 hx3 hy3, hcomb_lt b₁ x.2 y.2 hx4 hy4, ?_, ?_⟩
  · rw [show beta ^ 2 * (u * x.1 + v * y.1) + beta * (u * x.2 + v * y.2) =
        u * (beta ^ 2 * x.1 + beta * x.2) + v * (beta ^ 2 * y.1 + beta * y.2) by ring]
    exact hcomb_gt a₂ _ _ hx5 hy5
  · rw [show beta ^ 2 * (u * x.1 + v * y.1) + beta * (u * x.2 + v * y.2) =
        u * (beta ^ 2 * x.1 + beta * x.2) + v * (beta ^ 2 * y.1 + beta * y.2) by ring]
    exact hcomb_lt b₂ _ _ hx6 hy6

theorem oddRunRegion_isOpen (t : ℕ) : IsOpen (oddRunRegion t) :=
  isOpen_iUnion fun w => cellSet_isOpen w

/-- Distinct odd-digit words yield pairwise disjoint polygon cells. -/
theorem cellSet_pairwiseDisjoint (t : ℕ) :
    Pairwise (Function.onFun Disjoint (cellSet (t := t))) := by
  intro w₁ w₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp1 hp2
  apply hne
  -- Prove by strong induction on k < t that w₁ k = w₂ k and cellErr agrees up to k + 2
  have hstep : ∀ k : ℕ, (hk : k ≤ t) →
      (∀ j : ℕ, (hj : j < k) → w₁ ⟨j, by omega⟩ = w₂ ⟨j, by omega⟩) ∧
      (∀ m : ℕ, m < k + 2 → cellErr w₁ p.1 p.2 m = cellErr w₂ p.1 p.2 m) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun j hj => by omega, fun m hm => ?_⟩
      interval_cases m <;> rfl
    | succ k ih =>
      obtain ⟨ihw, ihe⟩ := ih (by omega)
      have hek : cellErr w₁ p.1 p.2 k = cellErr w₂ p.1 p.2 k := ihe k (by omega)
      have hek1 : cellErr w₁ p.1 p.2 (k + 1) = cellErr w₂ p.1 p.2 (k + 1) := ihe (k + 1) (by omega)
      have hid1 := cellErr_three_step_identity w₁ p.1 p.2 k
      have hid2 := cellErr_three_step_identity w₂ p.1 p.2 k
      have hd1 : wordDigit w₁ k = ((w₁ ⟨k, by omega⟩).toInt : ℝ) := by
        simp [wordDigit, show k < t by omega]
      have hd2 : wordDigit w₂ k = ((w₂ ⟨k, by omega⟩).toInt : ℝ) := by
        simp [wordDigit, show k < t by omega]
      have hdiff : ((w₁ ⟨k, by omega⟩).toInt : ℝ) - ((w₂ ⟨k, by omega⟩).toInt : ℝ) =
          cellErr w₁ p.1 p.2 (k + 2) - cellErr w₂ p.1 p.2 (k + 2) := by
        rw [← hd1, ← hd2, ← hid1, ← hid2, hek, hek1]
        ring
      have hlt1 := abs_lt.mp (hp1 (k + 2) (by omega))
      have hlt2 := abs_lt.mp (hp2 (k + 2) (by omega))
      have hint_abs : |((w₁ ⟨k, by omega⟩).toInt : ℝ) - ((w₂ ⟨k, by omega⟩).toInt : ℝ)| < 1 := by
        rw [hdiff, abs_lt]; constructor <;> linarith
      have hint : |(w₁ ⟨k, by omega⟩).toInt - (w₂ ⟨k, by omega⟩).toInt| < 1 := by
        exact_mod_cast hint_abs
      have heq_int : (w₁ ⟨k, by omega⟩).toInt = (w₂ ⟨k, by omega⟩).toInt := by
        have := abs_lt.mp hint; omega
      have heq_w : w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩ := OddDigit.toInt_injective heq_int
      have hek2 : cellErr w₁ p.1 p.2 (k + 2) = cellErr w₂ p.1 p.2 (k + 2) := by
        have : ((w₁ ⟨k, by omega⟩).toInt : ℝ) = ((w₂ ⟨k, by omega⟩).toInt : ℝ) := by rw [heq_int]
        linarith
      refine ⟨fun j hj => ?_, fun m hm => ?_⟩
      · by_cases hjk : j < k
        · exact ihw j hjk
        · have hj_eq : j = k := by omega
          subst hj_eq
          exact heq_w
      · by_cases hmk : m < k + 2
        · exact ihe m hmk
        · have hm_eq : m = k + 2 := by omega
          subst hm_eq
          exact hek2
  funext j
  exact (hstep t le_rfl).1 j.val j.isLt

/-- For `t = 0`, `oddRunRegion 0 = (-1/2, 1/2)^2`. -/
theorem oddRunRegion_zero : oddRunRegion 0 = openErrSquare := by
  ext p
  simp only [oddRunRegion, Set.mem_iUnion, cellSet, Set.mem_ofPred_eq, openErrSquare, Set.mem_prod,
    Set.mem_Ioo]
  constructor
  · rintro ⟨w, hw⟩
    have h0 := abs_lt.mp (hw 0 (by omega))
    have h1 := abs_lt.mp (hw 1 (by omega))
    simp only [cellErr] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Fin.elim0, fun m hm => ?_⟩
    interval_cases m
    · simpa [cellErr, abs_lt] using h0
    · simpa [cellErr, abs_lt] using h1

/-- Base case of Theorem 5: `p_0 = Area((-1/2, 1/2)^2) = 1`. -/
theorem oddRunArea_zero : oddRunArea 0 = 1 := by
  unfold oddRunArea
  rw [oddRunRegion_zero, openErrSquare, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- `p_t = ∑ w, Area(C_w)` (finite sum of the Euclidean areas of the disjoint convex polygons). -/
theorem oddRunArea_eq_sum_cells (t : ℕ) :
    oddRunArea t = ∑ w : Fin t → OddDigit, (volume (cellSet w)).toReal := by
  unfold oddRunArea oddRunRegion
  rw [measure_iUnion (cellSet_pairwiseDisjoint t) (fun w => (cellSet_isOpen w).measurableSet)]
  rw [tsum_fintype]
  have hfin : ∀ w : Fin t → OddDigit, volume (cellSet w) ≠ ⊤ := by
    intro w
    have hle : volume (cellSet w) ≤ volume openErrSquare :=
      measure_mono (cellSet_subset_openErrSquare w)
    have hsq : volume openErrSquare = 1 := by
      rw [openErrSquare, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo]
      norm_num
    rw [hsq] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact ENNReal.toReal_sum fun w _ => hfin w

/-- Every affine line in `ℝ × ℝ` has 2D Lebesgue measure zero. -/
private theorem volume_affine_line_eq_zero {u v c : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    volume {p : ℝ × ℝ | u * p.1 + v * p.2 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | u * p.1 + v * p.2 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rcases huv with hu | hv
  · rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm hmeas]
    have hslice : ∀ y : ℝ, volume {a : ℝ | u * a + v * y = c} = 0 := by
      intro y
      have hset : {a : ℝ | u * a + v * y = c} = {(c - v * y) / u} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [hu]; linarith
        · intro h; subst h; field_simp [hu]; ring
      rw [hset, Real.volume_singleton]
    simp only [Set.preimage_ofPred_eq, hslice, lintegral_zero]
  · rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hmeas]
    have hslice : ∀ x : ℝ, volume {a : ℝ | u * x + v * a = c} = 0 := by
      intro x
      have hset : {a : ℝ | u * x + v * a = c} = {(c - u * x) / v} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [hv]; linarith
        · intro h; subst h; field_simp [hv]; ring
      rw [hset, Real.volume_singleton]
    simp only [Set.preimage_ofPred_eq, hslice, lintegral_zero]

/-- Every cell `cellSet w` has 2D Lebesgue-null frontier (bounded by at most 6 affine lines). -/
theorem volume_frontier_cellSet {t : ℕ} (w : Fin t → OddDigit) :
    volume (frontier (cellSet w)) = 0 := by
  obtain ⟨a₀, b₀, a₁, b₁, a₂, b₂, heq⟩ := cellSet_eq_three_strips w
  let K : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ |
      a₀ ≤ p.1 ∧ p.1 ≤ b₀ ∧
      a₁ ≤ p.2 ∧ p.2 ≤ b₁ ∧
      a₂ ≤ beta ^ 2 * p.1 + beta * p.2 ∧ beta ^ 2 * p.1 + beta * p.2 ≤ b₂}
  have hKclosed : IsClosed K := by
    have hlin : Continuous (fun p : ℝ × ℝ => beta ^ 2 * p.1 + beta * p.2) := by fun_prop
    exact (isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_fst continuous_const).inter <|
      (isClosed_le continuous_const continuous_snd).inter <|
      (isClosed_le continuous_snd continuous_const).inter <|
      (isClosed_le continuous_const hlin).inter (isClosed_le hlin continuous_const)
  have hsubK : cellSet w ⊆ K := by
    rw [heq]
    rintro p ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le⟩
  have hcl : closure (cellSet w) ⊆ K := hKclosed.closure_subset_iff.mpr hsubK
  let L1 : Set (ℝ × ℝ) := {p | 1 * p.1 + 0 * p.2 = a₀}
  let L2 : Set (ℝ × ℝ) := {p | 1 * p.1 + 0 * p.2 = b₀}
  let L3 : Set (ℝ × ℝ) := {p | 0 * p.1 + 1 * p.2 = a₁}
  let L4 : Set (ℝ × ℝ) := {p | 0 * p.1 + 1 * p.2 = b₁}
  let L5 : Set (ℝ × ℝ) := {p | beta ^ 2 * p.1 + beta * p.2 = a₂}
  let L6 : Set (ℝ × ℝ) := {p | beta ^ 2 * p.1 + beta * p.2 = b₂}
  have hfront_sub : frontier (cellSet w) ⊆ L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5 ∪ L6 := by
    intro p hp
    rw [frontier, (cellSet_isOpen w).interior_eq] at hp
    have hK := hcl hp.1
    have hnot : p ∉ cellSet w := hp.2
    rw [heq] at hnot
    rcases hK with ⟨h1, h2, h3, h4, h5, h6⟩
    by_contra hnone
    simp only [Set.mem_union, Set.mem_ofPred_eq, L1, L2, L3, L4, L5, L6, one_mul, zero_mul,
      add_zero, zero_add, not_or] at hnone
    apply hnot
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hnone.1.1.1.1.1),
      lt_of_le_of_ne h2 hnone.1.1.1.1.2,
      lt_of_le_of_ne h3 (Ne.symm hnone.1.1.1.2),
      lt_of_le_of_ne h4 hnone.1.1.2,
      lt_of_le_of_ne h5 (Ne.symm hnone.1.2),
      lt_of_le_of_ne h6 hnone.2⟩
  have h01 : volume L1 = 0 := volume_affine_line_eq_zero (Or.inl one_ne_zero)
  have h02 : volume L2 = 0 := volume_affine_line_eq_zero (Or.inl one_ne_zero)
  have h03 : volume L3 = 0 := volume_affine_line_eq_zero (Or.inr one_ne_zero)
  have h04 : volume L4 = 0 := volume_affine_line_eq_zero (Or.inr one_ne_zero)
  have h05 : volume L5 = 0 := volume_affine_line_eq_zero (Or.inr beta_pos.ne')
  have h06 : volume L6 = 0 := volume_affine_line_eq_zero (Or.inr beta_pos.ne')
  have hunion : volume (L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5 ∪ L6) = 0 := by
    refine le_antisymm ?_ (bot_le)
    calc
      volume (L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5 ∪ L6)
          ≤ volume (L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5) + volume L6 := measure_union_le _ _
      _ ≤ volume (L1 ∪ L2 ∪ L3 ∪ L4) + volume L5 + volume L6 := by gcongr; exact measure_union_le _ _
      _ ≤ volume (L1 ∪ L2 ∪ L3) + volume L4 + volume L5 + volume L6 := by
            gcongr; exact measure_union_le _ _
      _ ≤ volume (L1 ∪ L2) + volume L3 + volume L4 + volume L5 + volume L6 := by
            gcongr; exact measure_union_le _ _
      _ ≤ volume L1 + volume L2 + volume L3 + volume L4 + volume L5 + volume L6 := by
            gcongr; exact measure_union_le _ _
      _ = 0 := by rw [h01, h02, h03, h04, h05, h06]; simp
  exact measure_mono_null hfront_sub hunion

/-- The finite union `oddRunRegion t` has 2D Lebesgue-null frontier. -/
theorem volume_frontier_oddRunRegion (t : ℕ) :
    volume (frontier (oddRunRegion t)) = 0 := by
  have hsub : frontier (oddRunRegion t) ⊆ ⋃ w : Fin t → OddDigit, frontier (cellSet w) := by
    intro p hp
    rw [frontier, (oddRunRegion_isOpen t).interior_eq] at hp
    have hcl : p ∈ ⋃ w : Fin t → OddDigit, closure (cellSet w) := by
      have hfin_cl : closure (⋃ w : Fin t → OddDigit, cellSet w) =
          ⋃ w : Fin t → OddDigit, closure (cellSet w) :=
        closure_iUnion_of_finite (fun w => cellSet w)
      exact hfin_cl ▸ hp.1
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hcl
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    rw [frontier, (cellSet_isOpen w).interior_eq]
    exact ⟨hw, fun hmem => hp.2 (Set.mem_iUnion.mpr ⟨w, hmem⟩)⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun w => volume_frontier_cellSet w

/-! ## Section 3: Area scaling by `torusEmbed` on the closed error square -/

/-- Global affine homeomorphism `(e₀, e₁) ↦ ((1 - e₀)/2, (1 - β e₀ - e₁)/2)` with Jacobian `1/4`. -/
noncomputable def torusShear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := ((1 - p.1) / 2, (1 - beta * p.1 - p.2) / 2)
  invFun q := (1 - 2 * q.1, 1 - beta * (1 - 2 * q.1) - 2 * q.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv q := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Smooth map of the error plane into `UnitAddTorus (Fin 2)` that embeds the closed error square,
given by
`(e₀, e₁) ↦ (((1 - e₀) / 2 : ℝ), ((1 - β e₀ - e₁) / 2 : ℝ)) mod ℤ^2`. -/
noncomputable def torusEmbed (p : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  (Homeomorph.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
    (((torusShear p).1 : UnitAddCircle), ((torusShear p).2 : UnitAddCircle))

theorem torusEmbed_apply_zero (p : ℝ × ℝ) :
    torusEmbed p 0 = (((1 - p.1) / 2 : ℝ) : UnitAddCircle) := rfl

theorem torusEmbed_apply_one (p : ℝ × ℝ) :
    torusEmbed p 1 = (((1 - beta * p.1 - p.2) / 2 : ℝ) : UnitAddCircle) := rfl

theorem torusEmbed_continuous : Continuous torusEmbed := by
  unfold torusEmbed
  refine (Homeomorph.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm.continuous.comp ?_
  exact Continuous.prodMk
    ((QuotientAddGroup.continuous_mk).comp (continuous_fst.comp torusShear.continuous))
    ((QuotientAddGroup.continuous_mk).comp (continuous_snd.comp torusShear.continuous))

theorem torusEmbed_isOpenMap : IsOpenMap torusEmbed := by
  have hq : IsOpenMap (fun x : ℝ => (x : UnitAddCircle)) := QuotientAddGroup.isOpenMap_coe
  exact (Homeomorph.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm.isOpenMap.comp
    ((hq.prodMap hq).comp torusShear.isOpenMap)

private theorem unitAddCircle_coe_eq_iff (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ m : ℤ, x - y = (m : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩

theorem torusEmbed_injOn_closedErrSquare : Set.InjOn torusEmbed closedErrSquare := by
  intro p hp q hq heq
  have h0 : torusEmbed p 0 = torusEmbed q 0 := congrFun heq 0
  have h1 : torusEmbed p 1 = torusEmbed q 1 := congrFun heq 1
  rw [torusEmbed_apply_zero, torusEmbed_apply_zero, unitAddCircle_coe_eq_iff] at h0
  obtain ⟨m₀, hm₀⟩ := h0
  have hp1 := hp.1
  have hq1 := hq.1
  have hm0_zero : m₀ = 0 := by
    have hlt : |(m₀ : ℝ)| < 1 := by
      rw [← hm₀, abs_lt]
      constructor <;> linarith [hp1.1, hp1.2, hq1.1, hq1.2]
    have hint : |m₀| < 1 := by exact_mod_cast hlt
    have := abs_lt.mp hint
    omega
  have hpq1 : p.1 = q.1 := by rw [hm0_zero] at hm₀; push_cast at hm₀; linarith
  rw [torusEmbed_apply_one, torusEmbed_apply_one, hpq1, unitAddCircle_coe_eq_iff] at h1
  obtain ⟨m₁, hm₁⟩ := h1
  have hp2 := hp.2
  have hq2 := hq.2
  have hm1_zero : m₁ = 0 := by
    have hlt : |(m₁ : ℝ)| < 1 := by
      rw [← hm₁, abs_lt]
      constructor <;> linarith [hp2.1, hp2.2, hq2.1, hq2.2]
    have hint : |m₁| < 1 := by exact_mod_cast hlt
    have := abs_lt.mp hint
    omega
  have hpq2 : p.2 = q.2 := by rw [hm1_zero] at hm₁; push_cast at hm₁; linarith
  exact Prod.ext hpq1 hpq2

private theorem haarAddCircle_eq_volume_unit :
    (AddCircle.haarAddCircle (T := (1 : ℝ)) : Measure UnitAddCircle) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simp only [ENNReal.ofReal_one, one_smul] at h
  exact h.symm

private theorem volume_preimage_sub_two_mul (c : ℝ) (s : Set ℝ) :
    volume ((fun v : ℝ => c - 2 * v) ⁻¹' s) = ENNReal.ofReal (1 / 2) * volume s := by
  have hcomp : (fun v : ℝ => c - 2 * v) ⁻¹' s = ((-2 : ℝ) * ·) ⁻¹' ((c + ·) ⁻¹' s) := by
    ext v; simp [sub_eq_add_neg]
  rw [hcomp, Real.volume_preimage_mul_left (by norm_num : (-2 : ℝ) ≠ 0),
    measure_preimage_add]
  norm_num

private theorem lintegral_comp_one_sub_two_mul (f : ℝ → ℝ≥0∞) :
    (∫⁻ u : ℝ, f (1 - 2 * u) ∂volume) = ENNReal.ofReal (1 / 2) * ∫⁻ x : ℝ, f x ∂volume := by
  have hrew : (fun u : ℝ => f (1 - 2 * u)) = (fun x : ℝ => f (1 + x)) ∘ ((-2 : ℝ) * ·) := by
    ext u; simp [sub_eq_add_neg]
  rw [hrew]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (-2 : ℝ) (by norm_num)).toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal (1 / 2) • volume := by
    change Measure.map ((-2 : ℝ) * ·) volume = _
    rw [Real.map_volume_mul_left (by norm_num : (-2 : ℝ) ≠ 0)]
    norm_num
  have h1 : ∫⁻ u : ℝ, (fun x : ℝ => f (1 + x)) (e u) ∂volume =
      ∫⁻ x : ℝ, f (1 + x) ∂(Measure.map e volume) :=
    (lintegral_map_equiv (fun x => f (1 + x)) e).symm
  change ∫⁻ u : ℝ, (fun x : ℝ => f (1 + x)) (e u) ∂volume = _
  rw [h1, hmap, lintegral_smul_measure, lintegral_add_left_eq_self]
  rfl

/-- **Exact area scaling by `1/4` under `torusEmbed` on the closed error square.**
For every measurable `A ⊆ [-1/2, 1/2]^2` whose image `torusEmbed '' A` is measurable,
`torusMeasure (torusEmbed '' A) = (1 / 4) * volume A`. -/
theorem torusMeasure_torusEmbed_image {A : Set (ℝ × ℝ)}
    (hAsub : A ⊆ closedErrSquare) (hAmeas : MeasurableSet A)
    (hVmeas : MeasurableSet (torusEmbed '' A)) :
    torusMeasure (torusEmbed '' A) = ENNReal.ofReal (1 / 4) * volume A := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  let V : Set (UnitAddTorus (Fin 2)) := torusEmbed '' A
  let V' : Set (UnitAddCircle × UnitAddCircle) := e.symm ⁻¹' V
  have hV'meas : MeasurableSet V' := e.symm.measurable hVmeas
  have hmp : MeasurePreserving e torusMeasure (volume.prod volume) := by
    unfold torusMeasure
    simpa only [haarAddCircle_eq_volume_unit] using
      measurePreserving_piFinTwo (fun _ : Fin 2 => (AddCircle.haarAddCircle (T := (1 : ℝ))))
  have hstep1 : torusMeasure V = (volume.prod volume) V' := by
    have hpre : e ⁻¹' V' = V := by
      ext x
      simp only [Set.mem_preimage, V', e.symm_apply_apply]
    rw [← hpre, ← hmp.measure_preimage hV'meas.nullMeasurableSet]
  rw [show torusMeasure (torusEmbed '' A) = torusMeasure V from rfl, hstep1,
    Measure.prod_apply hV'meas]
  -- Pull outer integral to Ioc 0 1 on ℝ via UnitAddCircle.lintegral_preimage
  rw [← UnitAddCircle.lintegral_preimage 0 (fun x : UnitAddCircle => volume (Prod.mk x ⁻¹' V'))]
  -- Evaluate the inner fiber measure for every u ∈ Ioc 0 1
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) (0 + 1),
      volume (Prod.mk (u : UnitAddCircle) ⁻¹' V') =
        ENNReal.ofReal (1 / 2) * volume (Prod.mk (1 - 2 * u) ⁻¹' A) := by
    intro u hu
    have hmeas_slice : MeasurableSet (Prod.mk (u : UnitAddCircle) ⁻¹' V') :=
      hV'meas.preimage measurable_prodMk_left
    let t0 : ℝ := (1 - beta * (1 - 2 * u)) / 2 - 1 / 2
    rw [AddCircle.add_projection_respects_measure 1 t0 hmeas_slice]
    have hslice_eq :
        ((↑) : ℝ → UnitAddCircle) ⁻¹' (Prod.mk (u : UnitAddCircle) ⁻¹' V') ∩ Set.Ioc t0 (t0 + 1) =
          (fun v : ℝ => 1 - beta * (1 - 2 * u) - 2 * v) ⁻¹' (Prod.mk (1 - 2 * u) ⁻¹' A) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, V', V, Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨p, hpA, hp_eq⟩, hv_lo, hv_hi⟩
        have hp_sq := hAsub hpA
        have hpair : (torusEmbed p 0, torusEmbed p 1) = ((u : UnitAddCircle), (v : UnitAddCircle)) := by
          have := congrArg e hp_eq
          simpa [e] using this
        have h0 : (((1 - p.1) / 2 : ℝ) : UnitAddCircle) = (u : UnitAddCircle) :=
          congrArg Prod.fst hpair
        have h1 : (((1 - beta * p.1 - p.2) / 2 : ℝ) : UnitAddCircle) = (v : UnitAddCircle) :=
          congrArg Prod.snd hpair
        have hu_mem : (1 - p.1) / 2 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
          constructor <;> linarith [hp_sq.1.1, hp_sq.1.2]
        have hp1_u : (1 - p.1) / 2 = u :=
          (AddCircle.coe_eq_coe_iff_of_mem_Ioc hu_mem hu).mp h0
        have hp1 : p.1 = 1 - 2 * u := by linarith
        have hv_mem : (1 - beta * p.1 - p.2) / 2 ∈ Set.Ioc t0 (t0 + 1) := by
          rw [hp1]
          dsimp only [t0]
          constructor <;> linarith [hp_sq.2.1, hp_sq.2.2]
        have hp2_v : (1 - beta * p.1 - p.2) / 2 = v :=
          (AddCircle.coe_eq_coe_iff_of_mem_Ioc hv_mem ⟨hv_lo, hv_hi⟩).mp h1
        have hp2 : p.2 = 1 - beta * (1 - 2 * u) - 2 * v := by rw [hp1] at hp2_v; linarith
        have hpeq : (1 - 2 * u, 1 - beta * (1 - 2 * u) - 2 * v) = p :=
          Prod.ext hp1.symm hp2.symm
        rwa [hpeq]
      · intro hmem
        have hsq := hAsub hmem
        refine ⟨⟨(1 - 2 * u, 1 - beta * (1 - 2 * u) - 2 * v), hmem, ?_⟩, ?_, ?_⟩
        · apply e.injective
          have hpair : e (torusEmbed (1 - 2 * u, 1 - beta * (1 - 2 * u) - 2 * v)) =
              ((u : UnitAddCircle), (v : UnitAddCircle)) := by
            ext1
            · change (((1 - (1 - 2 * u)) / 2 : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
              congr 1; ring
            · change (((1 - beta * (1 - 2 * u) - (1 - beta * (1 - 2 * u) - 2 * v)) / 2 : ℝ) :
                UnitAddCircle) = (v : UnitAddCircle)
              congr 1; ring
          simpa [e] using hpair
        · dsimp only [t0]; linarith [hsq.2.2]
        · dsimp only [t0]; linarith [hsq.2.1]
    rw [hslice_eq, volume_preimage_sub_two_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
  -- Extend integral from Ioc 0 1 to all of ℝ (integrand vanishes outside [1/4, 3/4] ⊆ Ioc 0 1)
  have hvanish : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) (0 + 1) →
      ENNReal.ofReal (1 / 2) * volume (Prod.mk (1 - 2 * u) ⁻¹' A) = 0 := by
    intro u hu
    have hempty : Prod.mk (1 - 2 * u) ⁻¹' A = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hsq := (hAsub hmem).1
      apply hu
      constructor <;> linarith [hsq.1, hsq.2]
    rw [hempty, measure_empty, mul_zero]
  have hfull :
      (∫⁻ u in Set.Ioc (0 : ℝ) (0 + 1),
          ENNReal.ofReal (1 / 2) * volume (Prod.mk (1 - 2 * u) ⁻¹' A) ∂volume) =
        ∫⁻ u : ℝ, ENNReal.ofReal (1 / 2) * volume (Prod.mk (1 - 2 * u) ⁻¹' A) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) (0 + 1)
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, hvanish u hu]
  rw [hfull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_one_sub_two_mul (fun x => volume (Prod.mk x ⁻¹' A)),
    ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hAmeas]

/-- The torus image `torusEmbed '' oddRunRegion t` has `torusMeasure`-null frontier. -/
theorem torusMeasure_frontier_torusEmbed_oddRunRegion (t : ℕ) :
    torusMeasure (frontier (torusEmbed '' oddRunRegion t)) = 0 := by
  have hcl_sub : closure (oddRunRegion t) ⊆ closedErrSquare := by
    have hcl_closed : IsClosed closedErrSquare := isClosed_Icc.prod isClosed_Icc
    exact hcl_closed.closure_subset_iff.mpr <|
      (oddRunRegion_subset_openErrSquare t).trans (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hcomp_cl : IsCompact (closure (oddRunRegion t)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hcl_sub
  have hcl_img_closed : IsClosed (torusEmbed '' closure (oddRunRegion t)) :=
    (hcomp_cl.image torusEmbed_continuous).isClosed
  have hfront_sub :
      frontier (torusEmbed '' oddRunRegion t) ⊆ torusEmbed '' frontier (oddRunRegion t) := by
    have hcl_img : closure (torusEmbed '' oddRunRegion t) ⊆
        torusEmbed '' closure (oddRunRegion t) :=
      hcl_img_closed.closure_subset_iff.mpr (Set.image_mono subset_closure)
    rw [frontier, (torusEmbed_isOpenMap _ (oddRunRegion_isOpen t)).interior_eq]
    intro y hy
    obtain ⟨x, hxcl, rfl⟩ := hcl_img hy.1
    refine ⟨x, ?_, rfl⟩
    rw [frontier, (oddRunRegion_isOpen t).interior_eq]
    exact ⟨hxcl, fun hx => hy.2 ⟨x, hx, rfl⟩⟩
  have hfront_sub_sq : frontier (oddRunRegion t) ⊆ closedErrSquare :=
    Set.sdiff_subset.trans hcl_sub
  have hfront_comp : IsCompact (frontier (oddRunRegion t)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_frontier hfront_sub_sq
  have hfront_img_meas : MeasurableSet (torusEmbed '' frontier (oddRunRegion t)) :=
    (hfront_comp.image torusEmbed_continuous).isClosed.measurableSet
  have hzero : torusMeasure (torusEmbed '' frontier (oddRunRegion t)) = 0 := by
    rw [torusMeasure_torusEmbed_image hfront_sub_sq isClosed_frontier.measurableSet hfront_img_meas,
      volume_frontier_oddRunRegion t, mul_zero]
  exact measure_mono_null hfront_sub hzero

/-! ## Section 4: Exact Correspondence with Kronecker Orbits and Theorem 5 -/

/-- Starting torus point `(β/2, β^2/2) mod ℤ^2` for odd integers `n = 2k + 1`. -/
noncomputable def oddStartX0 : UnitAddTorus (Fin 2) :=
  toTorus (fun i => if i = 0 then beta / 2 else beta ^ 2 / 2)

/-- Kronecker rotation vector `(β, β^2)`. -/
noncomputable def betaVec : Fin 2 → ℝ :=
  fun i => if i = 0 then beta else beta ^ 2

theorem kroneckerPt_odd_zero (k : ℕ) :
    kroneckerPt oddStartX0 betaVec k 0 = ((((2 * k + 1 : ℕ) : ℝ) * beta / 2 : ℝ) : UnitAddCircle) := by
  unfold kroneckerPt oddStartX0 betaVec toTorus
  simp only [Pi.add_apply, Pi.smul_apply, ↓reduceIte]
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← QuotientAddGroup.mk_add]
  congr 1
  push_cast
  ring

theorem kroneckerPt_odd_one (k : ℕ) :
    kroneckerPt oddStartX0 betaVec k 1 = ((((2 * k + 1 : ℕ) : ℝ) * beta ^ 2 / 2 : ℝ) : UnitAddCircle) := by
  unfold kroneckerPt oddStartX0 betaVec toTorus
  simp only [Pi.add_apply, Pi.smul_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← QuotientAddGroup.mk_add]
  congr 1
  push_cast
  ring

/-- Characterization of `HasOddRun n (t + 3)` given `HasOddRun n 3`:
it holds iff `(err n, err (T n)) ∈ oddRunRegion t`. -/
theorem hasOddRun_iff_err_mem_oddRunRegion {n t : ℕ} (hn : 1 ≤ n) (h3 : HasOddRun n 3) :
    HasOddRun n (t + 3) ↔ (err n, err (T n)) ∈ oddRunRegion t := by
  constructor
  · intro hrun
    -- Build the odd-digit word w : Fin t → OddDigit from three-step offsets
    have hex : ∀ j : Fin t, ∃ x : OddDigit,
        x.toInt = (T^[j.val + 3] n : ℤ) - 6 * (T^[j.val] n : ℤ) := by
      intro j
      have hj0 : Odd (T^[j.val] n) := hrun j.val (by omega)
      have hj1 : Odd (T (T^[j.val] n)) := by
        rw [← Function.iterate_succ_apply' T j.val n]; exact hrun (j.val + 1) (by omega)
      have hj2 : Odd (T^[2] (T^[j.val] n)) := by
        rw [← Function.iterate_add_apply, show 2 + j.val = j.val + 2 by omega]
        exact hrun (j.val + 2) (by omega)
      have hj3 : Odd (T^[3] (T^[j.val] n)) := by
        rw [← Function.iterate_add_apply, show 3 + j.val = j.val + 3 by omega]
        exact hrun (j.val + 3) (by omega)
      have hpos : 1 ≤ T^[j.val] n := T_iterate_pos hn j.val
      have habs := three_odd_steps_offset_abs_le_three hpos hj0 hj1 hj2
      have hodd := (three_odd_steps_odd_iff_offset_odd (T^[j.val] n)).mp hj3
      have hrew : T^[3] (T^[j.val] n) = T^[j.val + 3] n := by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      rw [hrew] at habs hodd
      exact OddDigit.exists_of_odd_abs_le_three hodd habs
    choose w hw using hex
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    -- Prove cellErr w (err n) (err (T n)) m = err (T^[m] n) for all m < t + 2
    have herr_eq : ∀ m : ℕ, m < t + 2 →
        cellErr w (err n) (err (T n)) m = err (T^[m] n) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        match m with
        | 0 => simp [cellErr]
        | 1 => simp [cellErr]
        | 2 =>
          simp only [cellErr, wordDigit, show 0 < t by omega, ↓reduceDIte]
          have h0 := hw ⟨0, by omega⟩
          have hid := three_odd_steps_error_eq n
          have hcast : ((w ⟨0, by omega⟩).toInt : ℝ) = ((T^[3] n : ℤ) - 6 * (n : ℤ) : ℝ) := by
            exact_mod_cast h0
          linarith
        | k + 3 =>
          have ihk := ih k (by omega) (by omega)
          simp only [cellErr, wordDigit, show k + 1 < t by omega, show k < t by omega, ↓reduceDIte]
          rw [ihk]
          have hwk : ((w ⟨k, by omega⟩).toInt : ℝ) =
              ((T^[k + 3] n : ℤ) - 6 * (T^[k] n : ℤ) : ℝ) := by
            exact_mod_cast hw ⟨k, by omega⟩
          have hwk1 : ((w ⟨k + 1, by omega⟩).toInt : ℝ) =
              ((T^[k + 4] n : ℤ) - 6 * (T^[k + 1] n : ℤ) : ℝ) := by
            exact_mod_cast hw ⟨k + 1, by omega⟩
          have ht1 : T (T^[k] n) = T^[k + 1] n := (Function.iterate_succ_apply' T k n).symm
          have ht4 : T (T^[k + 3] n) = T^[k + 4] n := (Function.iterate_succ_apply' T (k + 3) n).symm
          unfold err
          rw [ht1, ht4]
          push_cast at hwk hwk1 ⊢
          rw [hwk, hwk1]
          ring
    intro m hm
    rw [herr_eq m hm]
    exact abs_err_lt_half (hrun m (by omega)) (T_iterate_pos hn m)
  · rintro hmem
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hmem
    -- Inductively verify T^[k + 2] n is odd and err (T^[m] n) = cellErr w (err n) (err (T n)) m
    have hind : ∀ k : ℕ, k ≤ t →
        (∀ i : ℕ, i < k + 3 → Odd (T^[i] n)) ∧
        (∀ m : ℕ, m < k + 2 → err (T^[m] n) = cellErr w (err n) (err (T n)) m) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨h3, fun m hm => ?_⟩
        interval_cases m <;> simp [cellErr]
      | succ k ih =>
        obtain ⟨ih_odd, ih_err⟩ := ih (by omega)
        have hek := ih_err k (by omega)
        have hek1 := ih_err (k + 1) (by omega)
        have hthree := three_odd_steps_error_eq (T^[k] n)
        have ht1 : T (T^[k] n) = T^[k + 1] n := (Function.iterate_succ_apply' T k n).symm
        have ht2 : T^[2] (T^[k] n) = T^[k + 2] n := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        have ht3 : T^[3] (T^[k] n) = T^[k + 3] n := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        rw [ht1, ht2, ht3, hek, hek1] at hthree
        have hcid := cellErr_three_step_identity w (err n) (err (T n)) k
        have hwd : wordDigit w k = ((w ⟨k, by omega⟩).toInt : ℝ) := by
          simp [wordDigit, show k < t by omega]
        rw [hwd] at hcid
        set D : ℤ := (T^[k + 3] n : ℤ) - 6 * (T^[k] n : ℤ)
        have hdiff : (D : ℝ) - ((w ⟨k, by omega⟩).toInt : ℝ) =
            err (T^[k + 2] n) - cellErr w (err n) (err (T n)) (k + 2) := by
          unfold D; push_cast at hthree ⊢; linarith
        have herr_lt : |err (T^[k + 2] n)| < 1 / 2 :=
          abs_err_lt_half (ih_odd (k + 2) (by omega)) (T_iterate_pos hn (k + 2))
        have hcell_lt : |cellErr w (err n) (err (T n)) (k + 2)| < 1 / 2 := hw (k + 2) (by omega)
        have habs_lt : |(D : ℝ) - ((w ⟨k, by omega⟩).toInt : ℝ)| < 1 := by
          rw [hdiff, abs_lt]
          have h1 := abs_lt.mp herr_lt
          have h2 := abs_lt.mp hcell_lt
          constructor <;> linarith
        have hint : |D - (w ⟨k, by omega⟩).toInt| < 1 := by exact_mod_cast habs_lt
        have hDeq : D = (w ⟨k, by omega⟩).toInt := by
          have := abs_lt.mp hint; omega
        have hek2 : err (T^[k + 2] n) = cellErr w (err n) (err (T n)) (k + 2) := by
          have : (D : ℝ) = ((w ⟨k, by omega⟩).toInt : ℝ) := by exact_mod_cast hDeq
          linarith
        have hodd_next : Odd (T^[k + 3] n) := by
          have hoddD : Odd D := by rw [hDeq]; exact (w ⟨k, by omega⟩).toInt_odd
          rw [← ht3]
          rw [three_odd_steps_odd_iff_offset_odd]
          rwa [ht3]
        refine ⟨fun i hi => ?_, fun m hm => ?_⟩
        · by_cases hik : i < k + 3
          · exact ih_odd i hik
          · have hi_eq : i = k + 3 := by omega
            subst hi_eq
            exact hodd_next
        · by_cases hmk : m < k + 2
          · exact ih_err m hmk
          · have hm_eq : m = k + 2 := by omega
            subst hm_eq
            exact hek2
    exact (hind t le_rfl).1

/-- **Exact Torus Pullback Equivalence:**
For every `k : ℕ` and `t : ℕ`, the odd integer `2 k + 1` has `run(2 k + 1) ≥ t + 3` if and only if
the Kronecker orbit point `kroneckerPt oddStartX0 betaVec k` lies in `torusEmbed '' oddRunRegion t`. -/
theorem hasOddRun_iff_mem_torusEmbed (k t : ℕ) :
    HasOddRun (2 * k + 1) (t + 3) ↔
      kroneckerPt oddStartX0 betaVec k ∈ torusEmbed '' oddRunRegion t := by
  set n := 2 * k + 1
  have hn1 : 1 ≤ n := by omega
  have hodd0 : Odd n := ⟨k, rfl⟩
  constructor
  · intro hrun
    have h3 : HasOddRun n 3 := fun i hi => hrun i (by omega)
    have herr_mem : (err n, err (T n)) ∈ oddRunRegion t :=
      (hasOddRun_iff_err_mem_oddRunRegion hn1 h3).mp hrun
    refine ⟨(err n, err (T n)), herr_mem, ?_⟩
    funext i
    fin_cases i
    · change torusEmbed (err n, err (T n)) 0 = kroneckerPt oddStartX0 betaVec k 0
      rw [torusEmbed_apply_zero, kroneckerPt_odd_zero, unitAddCircle_coe_eq_iff]
      rcases h3 1 (by omega) with ⟨m₁, hm₁⟩
      refine ⟨-(m₁ : ℤ), ?_⟩
      simp only [Function.iterate_one] at hm₁
      have he0 : err n = (2 * (m₁ : ℝ) + 1) - beta * (n : ℝ) := by
        unfold err; rw [hm₁]; push_cast; ring
      dsimp only
      rw [show ((2 * k + 1 : ℕ) : ℝ) = (n : ℝ) from rfl, he0]
      push_cast
      ring
    · change torusEmbed (err n, err (T n)) 1 = kroneckerPt oddStartX0 betaVec k 1
      rw [torusEmbed_apply_one, kroneckerPt_odd_one, unitAddCircle_coe_eq_iff]
      rcases h3 2 (by omega) with ⟨m₂, hm₂⟩
      refine ⟨-(m₂ : ℤ), ?_⟩
      have hT2 : (T^[2] n : ℝ) = beta ^ 2 * (n : ℝ) + beta * err n + err (T n) := by
        have h1 := T_odd_eq_beta_mul_add_err n
        have h2 := T_odd_eq_beta_mul_add_err (T n)
        change (T (T n) : ℝ) = _
        rw [h2, h1]; ring
      have he1 : (2 * (m₂ : ℝ) + 1) = beta ^ 2 * (n : ℝ) + beta * err n + err (T n) := by
        rw [← hT2, hm₂]; push_cast; ring
      dsimp only
      rw [show ((2 * k + 1 : ℕ) : ℝ) = (n : ℝ) from rfl]
      push_cast
      linarith
  · rintro ⟨⟨e₀, e₁⟩, hmem, heq⟩
    have hsq := oddRunRegion_subset_openErrSquare t hmem
    have he0_abs : |e₀| < 1 / 2 := abs_lt.mpr hsq.1
    have he1_abs : |e₁| < 1 / 2 := abs_lt.mpr hsq.2
    -- Deduce T n is odd and err n = e₀ from coordinate 0
    have h0 : torusEmbed (e₀, e₁) 0 = kroneckerPt oddStartX0 betaVec k 0 := congrFun heq 0
    rw [torusEmbed_apply_zero, kroneckerPt_odd_zero, unitAddCircle_coe_eq_iff] at h0
    obtain ⟨m₁, hm₁⟩ := h0
    have hlin1 : beta * (n : ℝ) + e₀ = 2 * (-(m₁ : ℝ)) + 1 := by linarith
    have hm1_nonpos : -m₁ ≥ 0 := by
      have hbn : (1 : ℝ) < beta * (n : ℝ) := by
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [one_lt_beta]
      have hpos : (0 : ℝ) < 2 * (-(m₁ : ℝ)) + 1 := by linarith [hsq.1.1]
      have hint : (0 : ℤ) < 2 * (-m₁) + 1 := by exact_mod_cast hpos
      omega
    set n₁ : ℕ := (2 * (-m₁) + 1).toNat
    have hn1_cast : (n₁ : ℝ) = 2 * (-(m₁ : ℝ)) + 1 := by
      have hnn : 0 ≤ 2 * (-m₁) + 1 := by omega
      have hnat : (n₁ : ℤ) = 2 * (-m₁) + 1 := Int.toNat_of_nonneg hnn
      exact_mod_cast hnat
    have hTn : T n = n₁ := by
      rw [T_odd_eq_iff_real hodd0 hn1]
      have : (n₁ : ℝ) - (n : ℝ) * beta = e₀ := by linarith
      rwa [this]
    have herr0 : err n = e₀ := by unfold err; rw [hTn]; linarith
    have hodd1 : Odd (T n) := by
      rw [hTn]
      refine ⟨(-m₁).toNat, ?_⟩
      omega
    -- Deduce T^[2] n is odd and err (T n) = e₁ from coordinate 1
    have h1 : torusEmbed (e₀, e₁) 1 = kroneckerPt oddStartX0 betaVec k 1 := congrFun heq 1
    rw [torusEmbed_apply_one, kroneckerPt_odd_one, unitAddCircle_coe_eq_iff] at h1
    obtain ⟨m₂, hm₂⟩ := h1
    have hbn1 : beta * (n₁ : ℝ) = beta ^ 2 * (n : ℝ) + beta * e₀ := by
      have : (n₁ : ℝ) = beta * (n : ℝ) + e₀ := by linarith
      rw [this]; ring
    have hlin2 : beta * (n₁ : ℝ) + e₁ = 2 * (-(m₂ : ℝ)) + 1 := by linarith
    have hm2_nonpos : -m₂ ≥ 0 := by
      have hn1_pos : 1 ≤ n₁ := by rw [← hTn]; exact T_pos hn1
      have hbn : (1 : ℝ) < beta * (n₁ : ℝ) := by
        have hn1_r : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_pos
        nlinarith [one_lt_beta]
      have hpos : (0 : ℝ) < 2 * (-(m₂ : ℝ)) + 1 := by linarith [hsq.2.1]
      have hint : (0 : ℤ) < 2 * (-m₂) + 1 := by exact_mod_cast hpos
      omega
    set n₂ : ℕ := (2 * (-m₂) + 1).toNat
    have hn2_cast : (n₂ : ℝ) = 2 * (-(m₂ : ℝ)) + 1 := by
      have hnn : 0 ≤ 2 * (-m₂) + 1 := by omega
      have hnat : (n₂ : ℤ) = 2 * (-m₂) + 1 := Int.toNat_of_nonneg hnn
      exact_mod_cast hnat
    have hT2n : T^[2] n = n₂ := by
      change T (T n) = n₂
      rw [hTn, T_odd_eq_iff_real (by rwa [← hTn]) (by rw [← hTn]; exact T_pos hn1)]
      have : (n₂ : ℝ) - (n₁ : ℝ) * beta = e₁ := by linarith
      rwa [this]
    have herr1 : err (T n) = e₁ := by
      unfold err
      change (T^[2] n : ℝ) - beta * (T n : ℝ) = e₁
      rw [hT2n, hTn]
      linarith
    have hodd2 : Odd (T^[2] n) := by
      rw [hT2n]
      refine ⟨(-m₂).toNat, ?_⟩
      omega
    have h3 : HasOddRun n 3 := by
      intro i hi
      interval_cases i
      · exact hodd0
      · simpa using hodd1
      · exact hodd2
    rw [hasOddRun_iff_err_mem_oddRunRegion hn1 h3, herr0, herr1]
    exact hmem

/-- **Theorem 5 (`thm:odd-run-density` — Fixed-Length Odd-Run Density Law):**
For every fixed integer `r ≥ 3`, the natural density inside the odd positive integers of starts
`n = 2 k + 1` with `run(n) ≥ r` (`HasOddRun (2 k + 1) r`) equals `oddRunArea (r - 3) / 4`,
where `oddRunArea 0 = 1` and `oddRunArea t` is the total Euclidean area of the finite disjoint
union of open convex polygons (`cellSet w`, each with at most 6 sides) in `(-1/2, 1/2)^2`. -/
theorem odd_run_density_law (r : ℕ) (hr : 3 ≤ r) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) r)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (oddRunArea (r - 3) / 4)) := by
  set t := r - 3
  have hr_eq : r = t + 3 := by omega
  rw [hr_eq]
  let V : Set (UnitAddTorus (Fin 2)) := torusEmbed '' oddRunRegion t
  have hVopen : IsOpen V := torusEmbed_isOpenMap _ (oddRunRegion_isOpen t)
  have hVfront : torusMeasure (frontier V) = 0 := torusMeasure_frontier_torusEmbed_oddRunRegion t
  have hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * betaVec 0 + (c : ℝ) * betaVec 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    exact linIndep_one_beta_betaSq a b c (by simpa [betaVec] using h)
  have hweyl := weyl_open_nullFrontier_indicator oddStartX0 betaVec hindep V hVopen hVfront
  have hvol : (torusMeasure V).toReal = oddRunArea t / 4 := by
    have hsub : oddRunRegion t ⊆ closedErrSquare :=
      (oddRunRegion_subset_openErrSquare t).trans
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [torusMeasure_torusEmbed_image hsub (oddRunRegion_isOpen t).measurableSet hVopen.measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    unfold oddRunArea
    ring
  rw [hvol] at hweyl
  have hfreq :
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) (t + 3))).card : ℝ) / (N : ℝ)) =
      (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, V.indicator (fun _ => (1 : ℝ))
          (kroneckerPt oddStartX0 betaVec k)) := by
    ext N
    rw [div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : HasOddRun (2 * k + 1) (t + 3)
    · have hmem : kroneckerPt oddStartX0 betaVec k ∈ V := (hasOddRun_iff_mem_torusEmbed k t).mp hk
      simp [hk, hmem]
    · have hnot : kroneckerPt oddStartX0 betaVec k ∉ V := fun h =>
        hk ((hasOddRun_iff_mem_torusEmbed k t).mpr h)
      simp [hk, hnot]
  rwa [hfreq]

/-- Base-case specialization of Theorem 5: odd integers with `run(n) ≥ 3` have exact natural
density `1 / 4` inside the odd positive integers. -/
theorem odd_run_density_three :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => HasOddRun (2 * k + 1) 3)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  simpa [oddRunArea_zero] using odd_run_density_law 3 le_rfl

end CubeRoot6Map
