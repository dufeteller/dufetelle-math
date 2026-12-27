/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Periodic.CommonMarginal.OneTimeLaws
import Mathlib.MeasureTheory.Group.Measure
import Foundations.Analysis.FourierDifferenceQuotient

/-! Isometric translation and Fourier phases on the unit torus. -/

open MeasureTheory Filter LSV.CommonMarginal DufetelleMath.Analysis
open scoped InnerProductSpace ComplexConjugate Topology

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev Torus := UnitAddTorus (Fin 2)

/-- Addition of a vector preserves the normalized torus measure. -/
theorem measurePreserving_unitTorus_add (h : Torus) :
    MeasurePreserving (fun x : Torus => x+h) unitTorusVolume unitTorusVolume := by
  apply measurePreserving_pi
  intro i
  have e : AddCircle.haarAddCircle (T := 1) = (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,one_smul]
  rw [e]
  exact measurePreserving_add_right volume (h i)

/-- The spatial translation acts isometrically on Bochner field values on the torus. -/
def unitTorusTranslation (h : Torus) : TorusState →ₗᵢ[ℂ] TorusState :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Torus => x+h) (measurePreserving_unitTorus_add h)

theorem unitTorusTranslation_neg_apply (h : Torus) (u : TorusState) :
    unitTorusTranslation h (unitTorusTranslation (-h) u) = u := by
  let e : Torus → Torus := fun x => x+h
  let f : Torus → Torus := fun x => x + -h
  change Lp.compMeasurePreserving e (measurePreserving_unitTorus_add h)
    (Lp.compMeasurePreserving f (measurePreserving_unitTorus_add (-h)) u) = u
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hfe : f ∘ e = id := by funext x; simp [e,f,add_assoc]
  simpa only [hfe] using (Lp.compMeasurePreserving_id_apply u)

theorem unitTorus_mFourier_add_point (n : Fin 2 → ℤ) (x h : Torus) :
    UnitAddTorus.mFourier n (x+h) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n h := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem unitTorus_mFourier_neg_point (n : Fin 2 → ℤ) (h : Torus) :
    UnitAddTorus.mFourier n (-h) = conj (UnitAddTorus.mFourier n h) := by
  rw [← UnitAddTorus.mFourier_neg]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply,
    zsmul_neg, neg_smul]

/-- Translation multiplies every Fourier mode by its character at the shift. -/
theorem unitTorusTranslation_basis (h : Torus) (n : Fin 2 → ℤ) :
    unitTorusTranslation h (UnitAddTorus.mFourierBasis n : TorusState) =
      UnitAddTorus.mFourier n h • (UnitAddTorus.mFourierBasis n : TorusState) := by
  let p : TorusState := UnitAddTorus.mFourierBasis n
  apply Lp.ext
  have hp : p =ᵐ[unitTorusVolume] UnitAddTorus.mFourier n := by
    have hφ := UnitAddTorus.coeFn_mFourierLp 2 n
    rw [← UnitAddTorus.coe_mFourierBasis] at hφ
    change (p : Torus → ℂ) =ᵐ[unitTorusVolume] UnitAddTorus.mFourier n at hφ
    exact hφ
  have hq := (measurePreserving_unitTorus_add h).quasiMeasurePreserving.ae hp
  filter_upwards [Lp.coeFn_compMeasurePreserving p (measurePreserving_unitTorus_add h),
    Lp.coeFn_smul (UnitAddTorus.mFourier n h) p, hp, hq] with x ht hs hx hy
  change unitTorusTranslation h p x = p (x+h) at ht
  change (UnitAddTorus.mFourier n h • p) x = _ at hs
  change p (x+h) = UnitAddTorus.mFourier n (x+h) at hy
  change unitTorusTranslation h p x = (UnitAddTorus.mFourier n h • p) x
  rw [ht, hs, Pi.smul_apply, hy, hx, unitTorus_mFourier_add_point, smul_eq_mul, mul_comm]

/-- The Fourier coefficient of a translated field has the same phase
factor as its Fourier monomial. -/
theorem unitTorusTranslation_fourier_coeff (h : Torus) (u : TorusState) (n : Fin 2 → ℤ) :
    ⟪UnitAddTorus.mFourierBasis n, unitTorusTranslation h u⟫_ℂ =
      UnitAddTorus.mFourier n h * ⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ := by
  let p : TorusState := UnitAddTorus.mFourierBasis n
  have q := (unitTorusTranslation h).inner_map_map (unitTorusTranslation (-h) p) u
  rw [unitTorusTranslation_neg_apply] at q
  rw [q, unitTorusTranslation_basis, inner_smul_left, unitTorus_mFourier_neg_point, starRingEnd_self_apply]

/-- Shift the selected coordinate by a real distance modulo the period. -/
def unitTorusAxisShift (axis : Fin 2) (δ : ℝ) : Torus :=
  fun i => if i = axis then (δ : UnitAddCircle) else 0

/-- The phase of the axial shift has the angular frequency of that coordinate. -/
theorem unitTorus_mFourier_axis_shift (axis : Fin 2) (δ : ℝ) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (unitTorusAxisShift axis δ) =
      Complex.exp (δ • ((2 * Real.pi * n axis) • Complex.I)) := by
  classical
  unfold UnitAddTorus.mFourier
  change (∏ i : Fin 2, fourier (n i) (unitTorusAxisShift axis δ i)) = _
  rw [Finset.prod_eq_single axis]
  · rw [show unitTorusAxisShift axis δ axis = (δ : UnitAddCircle) by simp [unitTorusAxisShift],
      fourier_coe_apply]
    congr 1
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
      Complex.ofReal_one, div_one]
    ring
  · intro i _ hi
    rw [show unitTorusAxisShift axis δ i = 0 by simp [unitTorusAxisShift,hi], fourier_eval_zero]
  · simp

/-- Finite partial sums of the squared Fourier difference quotients are
bounded by the spatial difference quotient norm. -/
theorem unitTorus_fourierDifferenceQuotientSum_le (axis : Fin 2) (δ : ℝ) (u : TorusState)
    (S : Finset (Fin 2 → ℤ)) :
    (∑ n ∈ S, ‖⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ‖^2 *
      fourierDifferenceQuotientSq δ (2 * Real.pi * n axis)) ≤
      ‖((δ⁻¹ : ℝ) : ℂ) • (unitTorusTranslation (unitTorusAxisShift axis δ) u - u)‖^2 := by
  let h := unitTorusAxisShift axis δ
  let z := ((δ⁻¹ : ℝ) : ℂ) • (unitTorusTranslation h u - u)
  have hmode (n : Fin 2 → ℤ) : ‖⟪UnitAddTorus.mFourierBasis n,z⟫_ℂ‖^2 =
      ‖⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ‖^2 * fourierDifferenceQuotientSq δ (2 * Real.pi * n axis) := by
    dsimp only [z]
    rw [inner_smul_right, inner_sub_right, unitTorusTranslation_fourier_coeff,
      show UnitAddTorus.mFourier n h = _ from unitTorus_mFourier_axis_shift axis δ n]
    rw [← sub_one_mul, ← mul_assoc, norm_mul, mul_pow, fourierDifferenceQuotientSq, Complex.real_smul, mul_comm]
    simp only [Complex.real_smul]
  change _ ≤ ‖z‖^2
  rw [show (fun n : Fin 2 → ℤ => ‖⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ‖^2 *
    fourierDifferenceQuotientSq δ (2 * Real.pi * n axis)) =
    (fun n => ‖⟪UnitAddTorus.mFourierBasis n,z⟫_ℂ‖^2) from funext fun n => (hmode n).symm]
  exact Orthonormal.sum_inner_products_le (s := S) z UnitAddTorus.mFourierBasis.orthonormal

/-- A uniform difference quotient bound gives square summability of the
differentiated Fourier modes in the actual torus coordinates. -/
theorem unitTorus_derivativeModes_of_differenceQuotient_bound (axis : Fin 2) (u : TorusState)
    (B : ℝ)
    (hB : ∀ᶠ δ in 𝓝[≠] 0, ‖((δ⁻¹ : ℝ) : ℂ) •
      (unitTorusTranslation (unitTorusAxisShift axis δ) u - u)‖^2 ≤ B) :
    Summable (fun n : Fin 2 → ℤ => ‖⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ‖^2 *
      (2 * Real.pi * n axis)^2) ∧
      (∑' n : Fin 2 → ℤ, ‖⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ‖^2 * (2 * Real.pi * n axis)^2) ≤ B := by
  exact fourierDerivative_summable_of_differenceQuotient_bound (fun n : Fin 2 → ℤ => 2 * Real.pi * n axis)
    (fun n => ‖⟪UnitAddTorus.mFourierBasis n,u⟫_ℂ‖^2) (fun n => sq_nonneg _) B
    (fun S => hB.mono fun δ hδ => (unitTorus_fourierDifferenceQuotientSum_le axis δ u S).trans hδ)

/-- The time-integrated squared Fourier coefficient of a Bochner trajectory. -/
def unitTorusBochnerModeWeight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : Lp TorusState 2 μ) (n : Fin 2 → ℤ) : ℝ :=
  ∫ t, ‖⟪UnitAddTorus.mFourierBasis n,q t⟫_ℂ‖^2 ∂μ

theorem integrable_unitTorusBochner_mode_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : Lp TorusState 2 μ) (n : Fin 2 → ℤ) :
    Integrable (fun t => ‖⟪UnitAddTorus.mFourierBasis n,q t⟫_ℂ‖^2) μ := by
  let C := innerSL ℂ (UnitAddTorus.mFourierBasis n : TorusState)
  have h := C.comp_memLp q
  exact h.integrable_norm_pow (by norm_num)

/-- Bochner spatial translation on complex square-integrable torus fields. -/
def unitTorusBochnerTranslation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Torus) :
    Lp TorusState 2 μ →L[ℂ] Lp TorusState 2 μ :=
  (unitTorusTranslation h).toContinuousLinearMap.compLpL 2 μ

set_option maxHeartbeats 1100000 in
/-- A spatial difference quotient controls the time integral of every
finite set of squared Fourier modes. -/
theorem unitTorusBochner_fourierDifferenceQuotientSum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (axis : Fin 2) (δ : ℝ) (q : Lp TorusState 2 μ) (S : Finset (Fin 2 → ℤ)) :
    (∑ n ∈ S, unitTorusBochnerModeWeight q n * fourierDifferenceQuotientSq δ (2 * Real.pi * n axis)) ≤
      ‖((δ⁻¹ : ℝ) : ℂ) • (unitTorusBochnerTranslation μ (unitTorusAxisShift axis δ) q - q)‖^2 := by
  let h := unitTorusAxisShift axis δ
  let d : ℂ := (δ⁻¹ : ℝ)
  let A := unitTorusBochnerTranslation μ h
  let z := d • (A q-q)
  let C (n : Fin 2 → ℤ) := fourierDifferenceQuotientSq δ (2 * Real.pi * n axis)
  have hsum : (∑ n ∈ S, unitTorusBochnerModeWeight q n * C n) =
      ∫ t, ∑ n ∈ S, ‖⟪UnitAddTorus.mFourierBasis n,q t⟫_ℂ‖^2 * C n ∂μ := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun n _ => (integral_mul_const (C n) _).symm)
    · intro n hn
      exact (integrable_unitTorusBochner_mode_norm_sq q n).mul_const (C n)
  have hz : ‖z‖^2 = ∫ t, ‖z t‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hi : Integrable (fun t => ‖z t‖^2) μ := (Lp.memLp z).integrable_norm_pow (by norm_num)
  have hiS : Integrable (fun t => ∑ n ∈ S, ‖⟪UnitAddTorus.mFourierBasis n,q t⟫_ℂ‖^2 * C n) μ :=
    integrable_finsetSum _ fun n _ => (integrable_unitTorusBochner_mode_norm_sq q n).mul_const (C n)
  change (∑ n ∈ S, unitTorusBochnerModeWeight q n * C n) ≤ ‖z‖^2
  rw [hsum,hz]
  apply integral_mono_ae hiS hi
  filter_upwards [Lp.coeFn_smul d (A q-q), Lp.coeFn_sub (A q) q,
    (unitTorusTranslation h).toContinuousLinearMap.coeFn_compLpL (p := 2) q] with t ht hd hA
  change z t = d • (A q-q) t at ht
  change (A q-q) t = A q t-q t at hd
  change A q t = unitTorusTranslation h (q t) at hA
  rw [ht,hd,hA]
  exact unitTorus_fourierDifferenceQuotientSum_le axis δ (q t) S

/-- A Bochner difference quotient bound gives time-integrated square
summability of the differentiated spatial modes. -/
theorem unitTorusBochner_derivativeModes_of_differenceQuotient_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (axis : Fin 2) (q : Lp TorusState 2 μ) (B : ℝ)
    (hB : ∀ᶠ δ in 𝓝[≠] 0, ‖((δ⁻¹ : ℝ) : ℂ) •
      (unitTorusBochnerTranslation μ (unitTorusAxisShift axis δ) q - q)‖^2 ≤ B) :
    Summable (fun n : Fin 2 → ℤ => unitTorusBochnerModeWeight q n * (2 * Real.pi * n axis)^2) ∧
      (∑' n : Fin 2 → ℤ, unitTorusBochnerModeWeight q n * (2 * Real.pi * n axis)^2) ≤ B := by
  exact fourierDerivative_summable_of_differenceQuotient_bound (fun n : Fin 2 → ℤ => 2 * Real.pi * n axis)
    (unitTorusBochnerModeWeight q) (fun n => integral_nonneg (fun t => sq_nonneg _)) B
    (fun S => hB.mono fun δ hδ => (unitTorusBochner_fourierDifferenceQuotientSum_le axis δ q S).trans hδ)

end
end DufetelleMath.MathematicalFinance
