/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalTimewiseMomentBudgets
import LSV.Classical.OriginalGlobalDensityExtraction
import LSV.Classical.OriginalUniformHBudgets

/-! Primitive timewise moment estimates for the price-dependent source
of the reciprocal-moment derivative. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- The two primitive moments controlling (15.9) have common timewise
bounds on the actual periodic densities used in the existence proof. -/
theorem periodicEntropyFamily_price_source_primitive_timewise
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) (h : d.ClassicalSourceDerivatives) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let E := d.periodicEntropyFamily hT lam hlam.le μ₀
      let p := fun w => (E.limit n).density w
      let ν := rectangleMeasure g.initial.Lx g.initial.Ly
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z => p (t,z)*(g.timeV (t,z))⁻¹^4) ν ∧
        (∫ z, p (t,z)*(g.timeV (t,z))⁻¹^4 ∂ν) ≤ B ∧
        Integrable (fun z => p (t,z)*(g.timeV (t,z))^2*(g.timeLogX (t,z))^4) ν ∧
        (∫ z, p (t,z)*(g.timeV (t,z))^2*(g.timeLogX (t,z))^4 ∂ν) ≤ C := by
  let W := fun n w => d.classicalPrimitiveWeight 0 n w * (d.classicalLogField (1,0) n w)^2
  have hW : ∀ n, Measurable (W n) := by
    intro n
    exact (d.classicalPrimitiveWeight_measurable hT n lam hlam.le μ₀ 0).mul
      (((d.classicalScalarCurve hT n lam hlam.le μ₀).smooth_timeLogX
        (d.classicalScalarCurve_profile hT n lam hlam.le μ₀)).continuous.measurable.pow_const 2)
  have hgW : d.HasClassicalGrowth W :=
    (d.classicalPrimitiveWeight_growth 0).mul (d.classical_log_growth h).1.sq
  obtain ⟨B,hB,hInv⟩ := d.classical_actual_primitive_weight_moments_timewise
    hT lam hlam μ₀ hi₀ 1 4 (by norm_num)
  obtain ⟨C,hC,hSrc⟩ := d.classical_actual_uniform_weight_powers_timewise
    hT lam hlam μ₀ hi₀ W hW hgW 2 (by norm_num)
  refine ⟨B,C,hB,hC,?_⟩
  intro n g E p ν
  filter_upwards [hInv n (E.systems n) (E.limit n),hSrc n (E.systems n) (E.limit n)]
    with t htInv htSrc
  have hI (z : ℝ × ℝ) : p (t,z)*|d.classicalPrimitiveWeight 1 n (t,z)|^(4 : ℝ) =
      p (t,z)*(g.timeV (t,z))⁻¹^4 := by
    change p (t,z)*|(g.timeV (t,z))⁻¹|^(4 : ℝ) = _
    have hp : 0 ≤ (g.timeV (t,z))⁻¹ := inv_nonneg.mpr ((g.coeff t).pV z).le
    rw [abs_of_nonneg hp,Real.rpow_ofNat]
  have hS (z : ℝ × ℝ) : p (t,z)*|W n (t,z)|^(2 : ℝ) =
      p (t,z)*(g.timeV (t,z))^2*(g.timeLogX (t,z))^4 := by
    change p (t,z)*|g.timeV (t,z)*(g.timeLogX (t,z))^2|^(2 : ℝ) = _
    rw [Real.rpow_two,sq_abs]
    ring
  have hI' := funext hI
  have hS' := funext hS
  change Integrable (fun z => p (t,z)*|d.classicalPrimitiveWeight 1 n (t,z)|^(4 : ℝ)) ν ∧
    (∫ z, p (t,z)*|d.classicalPrimitiveWeight 1 n (t,z)|^(4 : ℝ) ∂ν) ≤ B at htInv
  change Integrable (fun z => p (t,z)*|W n (t,z)|^(2 : ℝ)) ν ∧
    (∫ z, p (t,z)*|W n (t,z)|^(2 : ℝ) ∂ν) ≤ C at htSrc
  rw [hI'] at htInv
  rw [hS'] at htSrc
  exact ⟨htInv.1,htInv.2,htSrc⟩

end LSV.OriginalLSVCoefficientValues
