/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveCommonLimitAssembly
import LSV.PositiveFactor.Scaffold.PhysicalModelInstantiation

/-! exterior occupation budgets in the reference cylinder, on the
same extraction as J. These scripts require Lean validation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}

abbrev PrimitiveCommon (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ) :=
  PositiveCommonLimit A.T A.T_pos
    (fun n => positiveSelectedPathLaw (F.selected μ I F.sourceDerivatives n))
    (fun n => (F.selected μ I F.sourceDerivatives n).curve.density) (logInitialLaw μ) q

variable (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
variable {q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ}

def PositiveInput.outerDensity (n : ℕ) : PositiveSpaceTime → ℝ :=
  (F.selected μ I F.sourceDerivatives n).curve.density

theorem positive_cylinder_time (T : ℝ) :
    ∀ᵐ w ∂positiveCylinder T, w.1 ∈ Icc 0 T := by
  exact Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)))

theorem PositiveInput.primitive_density_L1 (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T (fun n => F.outerDensity μ I (C.index n)) C.density :=
  ⟨C.integrable,fun n => (F.selected μ I F.sourceDerivatives (C.index n)).curve.integrable,C.strong_density⟩

/-- The selected curve's occupation identity transfers the actual budgets,
not just the integrability of a separate family of densities. -/
theorem PositiveInput.primitive_occupation_to_density (n : ℕ) (g : PositiveSpaceTime → ℝ)
    (hg : Measurable g)
    (hi : Integrable g (compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel
      (F.selected μ I F.sourceDerivatives n).curve.law
      (F.selected μ I F.sourceDerivatives n).curve.continuous)) :
    Integrable (fun w => g w*F.outerDensity μ I n w) (positiveCylinder A.T) ∧
      (∫ w,g w*F.outerDensity μ I n w ∂positiveCylinder A.T) =
        ∫ w,g w ∂(compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel
          (F.selected μ I F.sourceDerivatives n).curve.law
          (F.selected μ I F.sourceDerivatives n).curve.continuous) := by
  let Q := (F.selected μ I F.sourceDerivatives n).curve
  have hOcc : compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous =
      (positiveCylinder A.T).withDensity (fun w => ENNReal.ofReal (Q.density w)) :=
    Q.occupation
  change Integrable g (compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous) at hi
  rw [hOcc,integrable_withDensity_iff Q.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hi
  refine ⟨?_,?_⟩
  · refine hi.congr (ae_of_all _ (fun w => ?_))
    change g w * (ENNReal.ofReal (Q.density w)).toReal = g w * Q.density w
    rw [ENNReal.toReal_ofReal (Q.nonnegative w)]
  · change (∫ w,g w*Q.density w ∂positiveCylinder A.T) =
      ∫ w,g w ∂(compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous)
    rw [hOcc,integral_withDensity_ofReal (positiveCylinder A.T) Q.density Q.measurable.aemeasurable
      (ae_of_all _ Q.nonnegative)]
    simp only [mul_comm]

/-- One general weighted-product bridge for all the primitive outer fields. -/
theorem PositiveInput.primitive_weighted_L1 (C : PrimitiveCommon F μ I q)
    (gn : ℕ → PositiveSpaceTime → ℝ) (g : PositiveSpaceTime → ℝ)
    (s B : ℝ) (hs : 1 < s) (hgn : ∀ n, Measurable (gn n)) (hg : Measurable g)
    (ht : ∀ᵐ w ∂positiveCylinder A.T, Tendsto (fun n => gn (C.index n) w) atTop (𝓝 (g w)))
    (hb : ∀ n : ℕ,
      let Q := (F.selected μ I F.sourceDerivatives n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (fun w => |gn n w|^s) Ω ∧ (∫ w, |gn n w|^s ∂Ω) ≤ B) :
    FluxConvergesL1 A.T (fun n w => gn (C.index n) w*F.outerDensity μ I (C.index n) w)
      (fun w => g w*C.density w) := by
  have H (n : ℕ) := F.primitive_occupation_to_density μ I n
    (fun w => |gn n w|^s) (by simpa only [Real.norm_eq_abs] using (hgn n).norm.pow_const s) (hb n).1
  exact positive_weighted_flux_L1 A.T _ _ _ _ s B hs (F.primitive_density_L1 μ I C)
    (fun n => (F.selected μ I F.sourceDerivatives (C.index n)).curve.nonnegative)
    (fun n => hgn (C.index n)) hg ht (fun n => (H (C.index n)).1)
    (fun n => (H (C.index n)).2.trans_le (hb (C.index n)).2)

/-- A nonnegative two-exponential envelope for the square of a field
suffices; only positive moments are needed for the physical drift and
inverse log diffusion below. -/
theorem PositiveInput.primitive_square_envelope_L1 (C : PrimitiveCommon F μ I q)
    (gn : ℕ → PositiveSpaceTime → ℝ) (g : PositiveSpaceTime → ℝ)
    (r₁ r₂ K : ℝ) (hr₁ : -P.nu < r₁) (hr₂ : -P.nu < r₂) (hK : 0 ≤ K)
    (hgn : ∀ n, Measurable (gn n)) (hg : Measurable g)
    (ht : ∀ᵐ w ∂positiveCylinder A.T, Tendsto (fun n => gn (C.index n) w) atTop (𝓝 (g w)))
    (hdom : ∀ n t, t ∈ Icc 0 A.T → ∀ z : ℝ×ℝ,
      (gn n (t,z))^2 ≤ K*(Real.exp (r₁*z.2)+Real.exp (r₂*z.2))) :
    FluxConvergesL1 A.T (fun n w => gn (C.index n) w*F.outerDensity μ I (C.index n) w)
      (fun w => g w*C.density w) := by
  obtain ⟨B,_,hB⟩ := F.selected_envelope_budget μ I F.sourceDerivatives r₁ r₂ K hr₁ hr₂ hK
    (fun n w => (gn n w)^2) (fun n => (hgn n).pow_const 2)
    (fun n t ht z => ⟨sq_nonneg _,hdom n t ht z⟩)
  apply F.primitive_weighted_L1 μ I C gn g 2 B (by norm_num) hgn hg ht
  intro n
  simpa only [Real.rpow_two,sq_abs] using hB n

/-- The fixed normalized variance is controlled at an exponent strictly
larger than one, even when omega is arbitrarily close to nu. -/
theorem PositiveInput.primitive_variance_flux (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T
      (fun n w => Real.exp (F.logV w)*F.outerDensity μ I (C.index n) w)
      (fun w => Real.exp (F.logV w)*C.density w) := by
  obtain ⟨s,hs,_,hsg⟩ := common_exponent P.nu P.gamma P.omega P.gamma_nonneg P.omega_nonneg P.threshold
  have hs0 : 0 ≤ s := by linarith
  have hνω : s*P.omega < P.nu := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left P.gamma_nonneg) hs0).trans_lt hsg
  obtain ⟨B,_,hB⟩ := F.selected_variance_power_budget μ I F.sourceDerivatives s hs0 hνω
  have hm := (F.coefficients 0).ell_measurable.exp
  apply F.primitive_weighted_L1 μ I C (fun _ w => Real.exp (F.logV w)) (fun w => Real.exp (F.logV w)) s B hs
    (fun _ => hm) hm (ae_of_all _ (fun _ => tendsto_const_nhds))
  intro n
  simpa only [PositiveInput.coefficients,abs_of_pos (Real.exp_pos _)] using hB n

end
end LSV.PositiveFactor.Scaffold
