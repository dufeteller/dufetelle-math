/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCalibratedCurrents

/-! Logarithmic score formulas for the classical calibrated currents.
The two solutions in the relative comparison each use their own moment. -/

open scoped ContDiff

noncomputable section

namespace LSV.PeriodicLSVCoefficients

variable (d : PeriodicLSVCoefficients)

/-- The normalized price drift contains the logarithmic derivative of
the moment of the same density. -/
theorem classical_normalized_price_current (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p)
    (hp : ∀ z, 0 < p z) (pp : PeriodicXY p d.Lx d.Ly) (z : ℝ × ℝ) :
    let M := classicalConditionalMoment d.Ly p d.V
    (partialX (d.classicalPriceDensity p) z+d.classicalPriceDensity p z)/2 =
      p z*(d.classicalPriceVariance p z)*
        (partialX p z/p z-deriv (fun x => Real.log (M x)) z.1+
          deriv d.a z.1/d.a z.1+partialX d.V z/d.V z+1)/2 := by
  intro M
  obtain ⟨cM,_,pM⟩ :=
    classicalConditionalMoment_regular d.Lx d.Ly d.hLy p d.V cp (d.sV.of_le (by simp)) hp d.pV pp d.per_V
  have ha := (d.sa.differentiable (by simp) z.1).hasDerivAt
  have hv := smooth_slice_derivative_x d.V d.sV z.1 z.2
  have hp' := hasDerivAt_partialX_slice_of_contDiff_one p (cp.of_le (by norm_num)) z.1 z.2
  have hm : HasDerivAt M (deriv M z.1) z.1 :=
    (cM.differentiable (by norm_num) z.1).hasDerivAt
  have hlog := (hm.log (pM z.1).ne').deriv
  have hprod := (((ha.mul hv).div hm (pM z.1).ne').mul hp')
  have cP := (d.classicalCurrents_regular p cp hp pp).1
  have hd := (hasDerivAt_partialX_slice_of_contDiff_one _ (cP.of_le (by norm_num)) z.1 z.2).unique hprod
  have he : deriv (fun x => Real.log (M x)) z.1=deriv M z.1/M z.1 := hlog
  rw [he]
  change (partialX (d.classicalPriceDensity p) z+d.a z.1*d.V z/M z.1*p z)/2 =
    p z*(d.a z.1*d.V z/M z.1)*
      (partialX p z/p z-deriv M z.1/M z.1+deriv d.a z.1/d.a z.1+partialX d.V z/d.V z+1)/2
  simp only [Pi.mul_apply,Pi.div_apply,Prod.mk.eta] at hd
  rw [hd]
  have hMn : M z.1 ≠ 0 := (pM z.1).ne'
  field_simp [(d.pa z.1).ne',(d.pV z).ne',(hp z).ne',hMn]
  ring

/-- Differentiation of the mixed current in the factor coordinate
leaves the price-dependent conditional moment fixed. -/
theorem classical_normalized_mixed_current (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p)
    (hp : ∀ z, 0 < p z) (pp : PeriodicXY p d.Lx d.Ly) (z : ℝ × ℝ) :
    let M := classicalConditionalMoment d.Ly p d.V
    let K := d.classicalMixedKernel
    partialY (d.classicalMixedDensity p) z =
      p z*(partialY K z+K z*(partialY p z/p z))/Real.sqrt (M z.1) := by
  intro M K
  have cK := d.classicalMixedKernel_regular.1
  have hk := hasDerivAt_partialY_slice_of_contDiff_one K (cK.of_le (by norm_num)) z.1 z.2
  have hp' := hasDerivAt_partialY_slice_of_contDiff_one p (cp.of_le (by norm_num)) z.1 z.2
  have hprod := (hk.div_const (Real.sqrt (M z.1))).mul hp'
  have cC := (d.classicalCurrents_regular p cp hp pp).2.2.1
  have hd := (hasDerivAt_partialY_slice_of_contDiff_one _ (cC.of_le (by norm_num)) z.1 z.2).unique hprod
  rw [show (z.1,z.2) = z from Prod.mk.eta] at hd
  rw [hd]
  have hM := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy p d.V cp
    (d.sV.of_le (by simp)) hp d.pV pp d.per_V).2.2 z.1
  field_simp [(hp z).ne',(Real.sqrt_pos.mpr hM).ne']

/-- The factor current consists of the factor score and the drift
term common to both densities. -/
theorem classical_normalized_factor_current (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p)
    (hp : ∀ z, 0 < p z) (z : ℝ × ℝ) :
    d.classicalYCurrent p z = p z*((d.eta z.2)^2*(partialY p z/p z)/2+
      d.eta z.2*deriv d.eta z.2-d.b z.2) := by
  have he := (d.seta.differentiable (by simp) z.2).hasDerivAt
  have hp' := hasDerivAt_partialY_slice_of_contDiff_one p (cp.of_le (by norm_num)) z.1 z.2
  have hh : ContDiff ℝ 1 (d.classicalFactorDensity p) :=
    (((d.seta.of_le (by simp)).comp contDiff_snd).pow 2).mul (cp.of_le (by norm_num))
  have hd := (hasDerivAt_partialY_slice_of_contDiff_one _ hh z.1 z.2).unique ((he.pow 2).mul hp')
  rw [show (z.1,z.2) = z from Prod.mk.eta] at hd
  norm_num [Pi.pow_apply] at hd
  unfold classicalYCurrent
  rw [hd]
  field_simp [(hp z).ne']
  ring

/-- The current differences in the relative entropy balance. The
calibrating normalizers in the two currents remain separate. -/
theorem classical_relative_currents (p₁ p₂ : ℝ × ℝ → ℝ)
    (cp₁ : ContDiff ℝ 2 p₁) (cp₂ : ContDiff ℝ 2 p₂)
    (hp₁ : ∀ z, 0 < p₁ z) (hp₂ : ∀ z, 0 < p₂ z)
    (pp₁ : PeriodicXY p₁ d.Lx d.Ly) (pp₂ : PeriodicXY p₂ d.Lx d.Ly) (z : ℝ × ℝ) :
    let M₁ := classicalConditionalMoment d.Ly p₁ d.V
    let M₂ := classicalConditionalMoment d.Ly p₂ d.V
    let m₁ := deriv (fun x => Real.log (M₁ x)) z.1
    let m₂ := deriv (fun x => Real.log (M₂ x)) z.1
    let f₂ := partialX p₂ z/p₂ z
    let g₂ := partialY p₂ z/p₂ z
    let hx := partialX p₁ z/p₁ z-f₂
    let hy := partialY p₁ z/p₁ z-g₂
    let A₁ := d.classicalPriceVariance p₁ z
    let A₂ := d.classicalPriceVariance p₂ z
    let K := d.classicalMixedKernel
    let L₂ := f₂-m₂+deriv d.a z.1/d.a z.1+partialX d.V z/d.V z+1
    let J := partialY K z+K z*g₂
    d.classicalXCurrent p₁ z-(p₁ z/p₂ z)*d.classicalXCurrent p₂ z =
      p₁ z*(A₁*(hx-(m₁-m₂))/2+(A₁-A₂)*L₂/2+
        (K z/Real.sqrt (M₁ z.1))*hy+
        ((Real.sqrt (M₁ z.1))⁻¹-(Real.sqrt (M₂ z.1))⁻¹)*J) ∧
    d.classicalYCurrent p₁ z-(p₁ z/p₂ z)*d.classicalYCurrent p₂ z = p₁ z*(d.eta z.2)^2*hy/2 := by
  intro M₁ M₂ m₁ m₂ f₂ g₂ hx hy A₁ A₂ K L₂ J
  constructor
  · unfold classicalXCurrent
    rw [d.classical_normalized_price_current p₁ cp₁ hp₁ pp₁ z,
      d.classical_normalized_price_current p₂ cp₂ hp₂ pp₂ z,
      d.classical_normalized_mixed_current p₁ cp₁ hp₁ pp₁ z,
      d.classical_normalized_mixed_current p₂ cp₂ hp₂ pp₂ z]
    simp only [M₁, M₂, m₁, m₂, f₂, g₂, hx, hy, A₁, A₂, K, L₂, J]
    have hM₁ := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy p₁ d.V cp₁
      (d.sV.of_le (by simp)) hp₁ d.pV pp₁ d.per_V).2.2 z.1
    have hM₂ := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy p₂ d.V cp₂
      (d.sV.of_le (by simp)) hp₂ d.pV pp₂ d.per_V).2.2 z.1
    field_simp [(hp₁ z).ne',(hp₂ z).ne',(d.pa z.1).ne',(d.pV z).ne',
      (Real.sqrt_pos.mpr hM₁).ne',(Real.sqrt_pos.mpr hM₂).ne']
    ring
  · rw [d.classical_normalized_factor_current p₁ cp₁ hp₁ z,
      d.classical_normalized_factor_current p₂ cp₂ hp₂ z]
    rw [← mul_assoc,div_mul_cancel₀ _ (hp₂ z).ne']
    dsimp only [hy,g₂]
    ring

end LSV.PeriodicLSVCoefficients
