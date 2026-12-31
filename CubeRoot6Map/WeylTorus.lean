/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw

/-!
# 2D Weyl Equidistribution on `UnitAddTorus (Fin 2)`

Self-contained pure-kernel proof of 2-dimensional Weyl equidistribution on
`UnitAddTorus (Fin 2) = Fin 2 → AddCircle (1 : ℝ)` for any rotation vector `α : Fin 2 → ℝ`
such that `1, α 0, α 1` are linearly independent over `ℤ`:

1. `weyl_mFourier`: Birkhoff averages of every trigonometric monomial `mFourier h` converge to its
   Haar integral (via geometric sum cancellation for `h ≠ 0`).
2. `weyl_continuous_complex` & `weyl_continuous_real`: Density of trigonometric polynomials
   (`UnitAddTorus.span_mFourier_closure_eq_top`) extends convergence to all continuous functions.
3. `weyl_open_nullFrontier`: Sandwiching between continuous distance-ramp functions and applying
   dominated convergence proves that for every open set `V ⊆ UnitAddTorus (Fin 2)` with
   `volume (frontier V) = 0`, the hitting frequency of `x₀ + k • α` in `V` converges to
   `(volume V).toReal`.
-/

@[expose] public section

namespace CubeRoot6Map

open Filter MeasureTheory Topology
open scoped ENNReal

/-- The standard probability Haar measure on `UnitAddTorus (Fin 2)` (total volume `1`). -/
noncomputable def torusMeasure : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi (fun _ : Fin 2 => (AddCircle.haarAddCircle (T := (1 : ℝ))))

instance : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

/-- Coerce a real pair `α : Fin 2 → ℝ` into `UnitAddTorus (Fin 2)`. -/
def toTorus (α : Fin 2 → ℝ) : UnitAddTorus (Fin 2) :=
  fun i => (α i : UnitAddCircle)

/-- The Kronecker orbit point `x₀ + k • toTorus α` on `UnitAddTorus (Fin 2)`. -/
def kroneckerPt (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ) (k : ℕ) : UnitAddTorus (Fin 2) :=
  x₀ + (k : ℤ) • toTorus α

private theorem integral_mFourier_torusMeasure (h : Fin 2 → ℤ) :
    ∫ x, UnitAddTorus.mFourier h x ∂torusMeasure = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp [UnitAddTorus.mFourier_zero]
  · simp only [hh, ↓reduceIte]
    unfold torusMeasure UnitAddTorus.mFourier
    simp only [ContinuousMap.coe_mk]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have horth := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) 0 (h i)
    simp only [ContinuousMap.inner_toLp, fourier_zero, map_one, mul_one] at horth
    have hne : (0 : ℤ) ≠ h i := Ne.symm hi
    simp only [hne, ↓reduceIte] at horth
    exact horth

private theorem mFourier_kroneckerPt (h : Fin 2 → ℤ) (x₀ : UnitAddTorus (Fin 2))
    (α : Fin 2 → ℝ) (k : ℕ) :
    UnitAddTorus.mFourier h (kroneckerPt x₀ α k) =
      UnitAddTorus.mFourier h x₀ *
        (Complex.exp (2 * Real.pi * Complex.I * ((h 0 : ℝ) * α 0 + (h 1 : ℝ) * α 1))) ^ k := by
  unfold UnitAddTorus.mFourier kroneckerPt toTorus
  simp only [ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, Fin.prod_univ_two]
  have hcoord : ∀ i : Fin 2,
      fourier (h i) (x₀ i + (k : ℤ) • (α i : UnitAddCircle)) =
        fourier (h i) (x₀ i) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h i : ℝ) * α i))) := by
    intro i
    rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, ← fourier_apply,
      ← fourier_apply, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    congr 2
    push_cast
    ring
  rw [hcoord 0, hcoord 1]
  rw [← Complex.exp_nat_mul]
  have hexp_mul :
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h 0 : ℝ) * α 0))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h 1 : ℝ) * α 1))) =
      Complex.exp ((k : ℕ) * (2 * Real.pi * Complex.I * ((h 0 : ℝ) * α 0 + (h 1 : ℝ) * α 1))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    fourier (h 0) (x₀ 0) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h 0 : ℝ) * α 0))) *
      (fourier (h 1) (x₀ 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h 1 : ℝ) * α 1))))
        = (fourier (h 0) (x₀ 0) * fourier (h 1) (x₀ 1)) *
            (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h 0 : ℝ) * α 0))) *
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((h 1 : ℝ) * α 1)))) := by ring
    _ = _ := by rw [hexp_mul]

/-- Weyl equidistribution for every trigonometric monomial `mFourier h` on `UnitAddTorus (Fin 2)`. -/
theorem weyl_mFourier (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (h : Fin 2 → ℤ) :
    Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, UnitAddTorus.mFourier h (kroneckerPt x₀ α k))
      atTop (𝓝 (∫ x, UnitAddTorus.mFourier h x ∂torusMeasure)) := by
  rw [integral_mFourier_torusMeasure h]
  by_cases hh : h = 0
  · subst hh
    simp only [↓reduceIte, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (inv_mul_cancel₀ hN0).symm
  · simp only [hh, ↓reduceIte]
    set θ : ℝ := (h 0 : ℝ) * α 0 + (h 1 : ℝ) * α 1
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      unfold z at hz1
      rw [show (2 : ℂ) * Real.pi * Complex.I * θ = (θ : ℂ) * (2 * Real.pi * Complex.I) by ring] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨m, hm⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hθm : (θ : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi hm
      have hθr : θ = (m : ℝ) := by exact_mod_cast hθm
      have hlin : ((-m : ℤ) : ℝ) + (h 0 : ℝ) * α 0 + (h 1 : ℝ) * α 1 = 0 := by
        push_cast; unfold θ at hθr; linarith
      obtain ⟨_, h0, h1⟩ := hindep (-m) (h 0) (h 1) hlin
      apply hh
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hznorm : ‖z‖ = 1 := by
      unfold z
      have hrew : (2 : ℂ) * Real.pi * Complex.I * θ = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    have hbound : ∀ N : ℕ, 1 ≤ N →
        ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, UnitAddTorus.mFourier h (kroneckerPt x₀ α k)‖ ≤
          (2 / ‖z - 1‖) * ((N : ℝ)⁻¹) := by
      intro N hN
      have hsum :
          ∑ k ∈ Finset.range N, UnitAddTorus.mFourier h (kroneckerPt x₀ α k) =
            UnitAddTorus.mFourier h x₀ * ((z ^ N - 1) / (z - 1)) := by
        simp_rw [mFourier_kroneckerPt h x₀ α]
        rw [← Finset.mul_sum]
        have hz_eq : Complex.exp (2 * Real.pi * Complex.I * ((h 0 : ℝ) * α 0 + (h 1 : ℝ) * α 1)) = z := by
          unfold z θ; push_cast; rfl
        simp_rw [hz_eq]
        rw [geom_sum_eq hz_ne_one]
      rw [hsum, norm_mul, norm_mul, norm_div, norm_inv, Complex.norm_natCast]
      have hm_le : ‖UnitAddTorus.mFourier h x₀‖ ≤ 1 := by
        calc
          ‖UnitAddTorus.mFourier h x₀‖ ≤ ‖UnitAddTorus.mFourier h‖ :=
            ContinuousMap.norm_coe_le_norm _ _
          _ = 1 := UnitAddTorus.mFourier_norm
      have hzN_le : ‖z ^ N - 1‖ ≤ 2 := by
        calc
          ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
          _ = 2 := by rw [hznorm, one_pow]; norm_num
      have hzm1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_one)
      have hdiv_le : ‖z ^ N - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ :=
        div_le_div_of_nonneg_right hzN_le hzm1_pos.le
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      have h1 : ‖UnitAddTorus.mFourier h x₀‖ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ 1 * (2 / ‖z - 1‖) :=
        mul_le_mul hm_le hdiv_le (by positivity) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 hN_nonneg
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hzm1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_one)
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 / ‖z - 1‖) / ε)
    refine ⟨max M 1, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hN1 : 1 ≤ N := le_trans (le_max_right M 1) hN
    have hNM : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left M 1) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hstep := hbound N hN1
    have hlt : (2 / ‖z - 1‖) * (N : ℝ)⁻¹ < ε := by
      rw [mul_inv_lt_iff₀ hNpos]
      have h1 : (2 / ‖z - 1‖) < ε * (M : ℝ) := by
        have := (div_lt_iff₀ hε).mp hM
        linarith
      nlinarith
    linarith

/-- **2D Weyl Equidistribution for Continuous Complex Functions** on `UnitAddTorus (Fin 2)`. -/
theorem weyl_continuous_complex (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (f : C(UnitAddTorus (Fin 2), ℂ)) :
    Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k))
      atTop (𝓝 (∫ x, f x ∂torusMeasure)) := by
  -- First prove for every trigonometric polynomial in the ℂ-span of mFourier
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      Tendsto
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k))
        atTop (𝓝 (∫ x, g x ∂torusMeasure)) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨h, rfl⟩
      exact weyl_mFourier x₀ α hindep h
    · simp only [ContinuousMap.zero_apply, Finset.sum_const_zero, mul_zero, integral_zero]
      exact tendsto_const_nhds
    · intro g₁ g₂ _ _ ih₁ ih₂
      have hint1 : Integrable g₁ torusMeasure := g₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable g₂ torusMeasure := g₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hsum_eq :
          (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (g₁ + g₂) (kroneckerPt x₀ α k)) =
          (fun N : ℕ =>
            ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g₁ (kroneckerPt x₀ α k) +
            ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g₂ (kroneckerPt x₀ α k)) := by
        ext N
        simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
      rw [hsum_eq]
      have hint_eq : ∫ x, (g₁ + g₂) x ∂torusMeasure =
          (∫ x, g₁ x ∂torusMeasure) + (∫ x, g₂ x ∂torusMeasure) :=
        integral_add hint1 hint2
      rw [hint_eq]
      exact ih₁.add ih₂
    · intro c g _ ih
      have hsmul_eq :
          (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (c • g) (kroneckerPt x₀ α k)) =
          (fun N : ℕ => c * (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k))) := by
        ext N
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hsmul_eq]
      have hint_eq : ∫ x, (c • g) x ∂torusMeasure = c * ∫ x, g x ∂torusMeasure := by
        simpa [smul_eq_mul] using integral_smul c (fun x => g x) (μ := torusMeasure)
      rw [hint_eq]
      exact ih.const_mul c
  -- Extend from dense span to all continuous functions via ε/3 argument
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) :
      Set C(UnitAddTorus (Fin 2), ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨g, hg_mem, hg_dist⟩ := hdense (ε / 3) (by positivity)
  have hg_norm : ‖f - g‖ < ε / 3 := by simpa [dist_eq_norm] using hg_dist
  have hg_tend := Metric.tendsto_atTop.mp (hspan g hg_mem) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hg_tend
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hmid :
      ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k) -
          ∫ x, g x ∂torusMeasure‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN0
  have havg_diff :
      ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) -
        ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k)‖ ≤ ε / 3 := by
    have hrew :
        ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) -
          ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k) =
        ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (f - g) (kroneckerPt x₀ α k) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ k ∈ Finset.range N, (f - g) (kroneckerPt x₀ α k)‖ ≤ (N : ℝ) * (ε / 3) := by
      calc
        ‖∑ k ∈ Finset.range N, (f - g) (kroneckerPt x₀ α k)‖
            ≤ ∑ k ∈ Finset.range N, ‖(f - g) (kroneckerPt x₀ α k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (ε / 3) := by
              apply Finset.sum_le_sum
              intro k _
              exact le_trans (ContinuousMap.norm_coe_le_norm (f - g) _) hg_norm.le
        _ = (N : ℝ) * (ε / 3) := by simp
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    calc
      (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (f - g) (kroneckerPt x₀ α k)‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε / 3 := by field_simp [hNpos.ne']
  have hint_diff :
      ‖(∫ x, f x ∂torusMeasure) - (∫ x, g x ∂torusMeasure)‖ ≤ ε / 3 := by
    have hf_int : Integrable f torusMeasure := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable g torusMeasure := g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hg_int]
    calc
      ‖∫ x, (f x - g x) ∂torusMeasure‖ ≤ ∫ x, ‖f x - g x‖ ∂torusMeasure :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (ε / 3) ∂torusMeasure := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun x => ?_)
            exact le_trans (ContinuousMap.norm_coe_le_norm (f - g) x) hg_norm.le
      _ = ε / 3 := by simp
  rw [dist_eq_norm]
  calc
    ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) - ∫ x, f x ∂torusMeasure‖
        = ‖(((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) -
              ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k)) +
            (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k) -
              ∫ x, g x ∂torusMeasure) -
            ((∫ x, f x ∂torusMeasure) - (∫ x, g x ∂torusMeasure))‖ := by ring_nf
    _ ≤ ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) -
          ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k)‖ +
        ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k) -
          ∫ x, g x ∂torusMeasure‖ +
        ‖(∫ x, f x ∂torusMeasure) - (∫ x, g x ∂torusMeasure)‖ := by
          have h1 := norm_sub_le
            ((((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) -
                ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k)) +
              (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k) -
                ∫ x, g x ∂torusMeasure))
            ((∫ x, f x ∂torusMeasure) - (∫ x, g x ∂torusMeasure))
          have h2 := norm_add_le
            (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) -
              ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k))
            (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, g (kroneckerPt x₀ α k) -
              ∫ x, g x ∂torusMeasure)
          linarith
    _ < ε := by linarith

/-- **2D Weyl Equidistribution for Continuous Real Functions** on `UnitAddTorus (Fin 2)`. -/
theorem weyl_continuous_real (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (f : C(UnitAddTorus (Fin 2), ℝ)) :
    Tendsto
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k))
      atTop (𝓝 (∫ x, f x ∂torusMeasure)) := by
  let fc : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := (Complex.continuous_re.tendsto _).comp (weyl_continuous_complex x₀ α hindep fc)
  have hlhs :
      (fun N : ℕ => (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, fc (kroneckerPt x₀ α k)).re) =
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k)) := by
    ext N
    have hcast : ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, fc (kroneckerPt x₀ α k) =
        ((((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, f (kroneckerPt x₀ α k) : ℝ) : ℂ) := by
      simp [fc]
    rw [hcast, Complex.ofReal_re]
  have hrhs : (∫ x, fc x ∂torusMeasure).re = ∫ x, f x ∂torusMeasure := by
    have hfc_int : Integrable fc torusMeasure :=
      fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hfc_int
    simpa [fc] using hcomm.symm
  rw [Function.comp_def] at h
  rw [hlhs, hrhs] at h
  exact h

/-- **2D Weyl Equidistribution for Open Sets with Null Frontier (Indicator Form):**
Assume that `1, α 0, α 1` are linearly independent over `ℤ`. If `V ⊆ UnitAddTorus (Fin 2)` is open
and `torusMeasure (frontier V) = 0`, then the Birkhoff average of `V.indicator 1` along
`x₀ + k • α` converges to the Haar probability `(torusMeasure V).toReal`. -/
theorem weyl_open_nullFrontier_indicator (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (V : Set (UnitAddTorus (Fin 2))) (hVopen : IsOpen V)
    (hVfront : torusMeasure (frontier V) = 0) :
    Tendsto
      (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, V.indicator (fun _ => (1 : ℝ)) (kroneckerPt x₀ α k))
      atTop (𝓝 (torusMeasure V).toReal) := by
  classical
  -- Handle trivial cases V = ∅ and V = univ
  by_cases hVempty : V = ∅
  · subst hVempty
    simp only [Set.indicator_empty, Finset.sum_const_zero, mul_zero,
      measure_empty, ENNReal.toReal_zero]
    exact tendsto_const_nhds
  by_cases hVuniv : V = Set.univ
  · subst hVuniv
    simp only [Set.indicator_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      measure_univ, ENNReal.toReal_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (inv_mul_cancel₀ hN0).symm
  have hV_nonempty : V.Nonempty := Set.nonempty_iff_ne_empty.mpr hVempty
  have hVc_nonempty : Vᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact hVuniv h
  -- Lower continuous approximations g_m (x) = min 1 (m * infDist x Vᶜ)
  let g : ℕ → C(UnitAddTorus (Fin 2), ℝ) := fun m =>
    ⟨fun x => min 1 ((m : ℝ) * Metric.infDist x Vᶜ), by
      exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Vᶜ))⟩
  -- Upper continuous approximations h_m (x) = max 0 (1 - m * infDist x (closure V))
  let h : ℕ → C(UnitAddTorus (Fin 2), ℝ) := fun m =>
    ⟨fun x => max 0 (1 - (m : ℝ) * Metric.infDist x (closure V)), by
      exact continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt (closure V))))⟩
  have hg_le : ∀ m x, g m x ≤ V.indicator (fun _ => (1 : ℝ)) x := by
    intro m x
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx, g, ContinuousMap.coe_mk]
      exact min_le_left _ _
    · simp only [Set.indicator_of_notMem hx, g, ContinuousMap.coe_mk]
      have hd0 : Metric.infDist x Vᶜ = 0 := Metric.infDist_zero_of_mem hx
      rw [hd0, mul_zero]
      exact min_le_right _ _
  have hh_ge : ∀ m x, V.indicator (fun _ => (1 : ℝ)) x ≤ h m x := by
    intro m x
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx, h, ContinuousMap.coe_mk]
      have hd0 : Metric.infDist x (closure V) = 0 :=
        Metric.infDist_zero_of_mem (subset_closure hx)
      rw [hd0, mul_zero, sub_zero]
      exact le_max_right _ _
    · simp only [Set.indicator_of_notMem hx, h, ContinuousMap.coe_mk]
      exact le_max_left _ _
  have hg_tend_pt : ∀ x, Tendsto (fun m : ℕ => g m x) atTop (𝓝 (V.indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx]
      have hpos : 0 < Metric.infDist x Vᶜ :=
        (hVopen.isClosed_compl.notMem_iff_infDist_pos hVc_nonempty).mp (by simpa using hx)
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist x Vᶜ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 ≤ (m : ℝ) * Metric.infDist x Vᶜ := by
        have := (div_lt_iff₀ hpos).mp hM
        nlinarith
      simp only [g, ContinuousMap.coe_mk]
      exact (min_eq_left h1).symm
    · simp only [Set.indicator_of_notMem hx, g, ContinuousMap.coe_mk]
      have hd0 : Metric.infDist x Vᶜ = 0 := Metric.infDist_zero_of_mem hx
      simp [hd0]
  have hh_tend_pt : ∀ x, Tendsto (fun m : ℕ => h m x) atTop
      (𝓝 ((closure V).indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ∈ closure V
    · simp only [Set.indicator_of_mem hx, h, ContinuousMap.coe_mk]
      have hd0 : Metric.infDist x (closure V) = 0 := Metric.infDist_zero_of_mem hx
      simp [hd0]
    · simp only [Set.indicator_of_notMem hx]
      have hpos : 0 < Metric.infDist x (closure V) :=
        (isClosed_closure.notMem_iff_infDist_pos (hV_nonempty.closure)).mp hx
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist x (closure V))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 ≤ (m : ℝ) * Metric.infDist x (closure V) := by
        have := (div_lt_iff₀ hpos).mp hM
        nlinarith
      simp only [h, ContinuousMap.coe_mk]
      exact (max_eq_left (by linarith)).symm
  have hg_int_tend :
      Tendsto (fun m : ℕ => ∫ x, g m x ∂torusMeasure) atTop (𝓝 (torusMeasure V).toReal) := by
    have hval : ∫ x, V.indicator (fun _ => (1 : ℝ)) x ∂torusMeasure = (torusMeasure V).toReal := by
      rw [integral_indicator hVopen.measurableSet, integral_const]
      simp [Measure.real]
    rw [← hval]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_
      (ae_of_all _ hg_tend_pt)
    · intro m; exact (g m).continuous.aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun x => ?_
      have h0 : 0 ≤ g m x := by
        simp only [g, ContinuousMap.coe_mk]
        exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg)
      have h1 : g m x ≤ 1 := by simp only [g, ContinuousMap.coe_mk]; exact min_le_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
  have hcl_vol : torusMeasure (closure V) = torusMeasure V := by
    have hsub : closure V = V ∪ frontier V := by
      rw [frontier, hVopen.interior_eq]
      exact (Set.union_sdiff_cancel subset_closure).symm
    rw [hsub]
    apply le_antisymm
    · calc
        torusMeasure (V ∪ frontier V) ≤ torusMeasure V + torusMeasure (frontier V) :=
          measure_union_le _ _
        _ = torusMeasure V := by rw [hVfront, add_zero]
    · exact measure_mono Set.subset_union_left
  have hh_int_tend :
      Tendsto (fun m : ℕ => ∫ x, h m x ∂torusMeasure) atTop (𝓝 (torusMeasure V).toReal) := by
    have hval : ∫ x, (closure V).indicator (fun _ => (1 : ℝ)) x ∂torusMeasure =
        (torusMeasure V).toReal := by
      rw [integral_indicator isClosed_closure.measurableSet, integral_const]
      simp [Measure.real, hcl_vol]
    rw [← hval]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_
      (ae_of_all _ hh_tend_pt)
    · intro m; exact (h m).continuous.aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun x => ?_
      have h0 : 0 ≤ h m x := by simp only [h, ContinuousMap.coe_mk]; exact le_max_left _ _
      have h1 : h m x ≤ 1 := by
        simp only [h, ContinuousMap.coe_mk]
        have hinf : 0 ≤ Metric.infDist x (closure V) := Metric.infDist_nonneg
        have hmul : 0 ≤ (m : ℝ) * Metric.infDist x (closure V) :=
          mul_nonneg (Nat.cast_nonneg m) hinf
        exact max_le zero_le_one (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
  -- Sandwich the Birkhoff averages between g_m and h_m
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp hg_int_tend) (ε / 2) (by positivity)
  obtain ⟨m₂, hm₂⟩ := (Metric.tendsto_atTop.mp hh_int_tend) (ε / 2) (by positivity)
  set m := max m₁ m₂
  have hgm_close : (torusMeasure V).toReal - ε / 2 < ∫ x, g m x ∂torusMeasure := by
    have := hm₁ m (le_max_left m₁ m₂)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hhm_close : ∫ x, h m x ∂torusMeasure < (torusMeasure V).toReal + ε / 2 := by
    have := hm₂ m (le_max_right m₁ m₂)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (weyl_continuous_real x₀ α hindep (g m)))
    (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (weyl_continuous_real x₀ α hindep (h m)))
    (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have havg_lo :
      ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, g m (kroneckerPt x₀ α k) ≤
        ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, V.indicator (fun _ => (1 : ℝ)) (kroneckerPt x₀ α k) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hg_le m _) (by positivity)
  have havg_hi :
      ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, V.indicator (fun _ => (1 : ℝ)) (kroneckerPt x₀ α k) ≤
        ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, h m (kroneckerPt x₀ α k) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hh_ge m _) (by positivity)
  have h1 := hN₁ N (le_trans (le_max_left N₁ N₂) hN)
  have h2 := hN₂ N (le_trans (le_max_right N₁ N₂) hN)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- **2D Weyl Equidistribution for Open Sets with Null Frontier (Cardinality Form):**
Assume that `1, α 0, α 1` are linearly independent over `ℤ`. If `V ⊆ UnitAddTorus (Fin 2)` is open
and `torusMeasure (frontier V) = 0`, then the hitting frequency `|{k < N : x₀ + k • α ∈ V}| / N`
converges to the Haar probability `(torusMeasure V).toReal`. -/
theorem weyl_open_nullFrontier (x₀ : UnitAddTorus (Fin 2)) (α : Fin 2 → ℝ)
    (hindep : ∀ (a b c : ℤ), (a : ℝ) + (b : ℝ) * α 0 + (c : ℝ) * α 1 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0)
    (V : Set (UnitAddTorus (Fin 2))) [DecidablePred (· ∈ V)] (hVopen : IsOpen V)
    (hVfront : torusMeasure (frontier V) = 0) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => kroneckerPt x₀ α k ∈ V)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (torusMeasure V).toReal) := by
  have hfreq :
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => kroneckerPt x₀ α k ∈ V)).card : ℝ) / (N : ℝ)) =
      (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, V.indicator (fun _ => (1 : ℝ)) (kroneckerPt x₀ α k)) := by
    ext N
    rw [div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : kroneckerPt x₀ α k ∈ V <;> simp [hk]
  rw [hfreq]
  exact weyl_open_nullFrontier_indicator x₀ α hindep V hVopen hVfront

end CubeRoot6Map
