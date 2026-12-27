/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Lemma1512
import LSV.StrongExistence.WeakConditionalLogTest

/-! The exact four fluxes of a selected Fourier limit expressed in the
six spatial jets of the classical-test closure. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalPeriodicScalarCurve

/-- The actual generator fluxes on the time–space rectangle, in the order
of the value and the five spatial derivatives of the test. -/
def forwardJetFluxes (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) :
    Fin 6 → ℝ × (ℝ × ℝ) → ℝ :=
  let F := fun (i : Fin 4) (w : ℝ × (ℝ × ℝ)) => g.limitGeneratorFluxes p i ((w.1,w.2.1),w.2.2)
  ![fun _ => 0,fun w => -(F 0 w/2), F 3, fun w => F 0 w/2,F 1, fun w => F 2 w/2]

theorem limitGeneratorKernel_eq_jet_sum (g : ClassicalPeriodicScalarCurve)
    (p : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (w : (ℝ × ℝ) × ℝ) :
    g.limitGeneratorKernel p β φ w = ∑ j : Fin 6,
      (β w.1.1*spatialTestJet φ j (w.1.2,w.2))*g.forwardJetFluxes p j (w.1.1,(w.1.2,w.2)) := by
  rcases w with ⟨⟨t,x⟩,y⟩
  simp only [limitGeneratorKernel, limitGeneratorFluxes, generatorTestWeights, forwardJetFluxes, spatialTestJet,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, add_zero]
  ring

end LSV.ClassicalPeriodicScalarCurve

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly
local notation "ν" => rectangleMeasure g.initial.Lx g.initial.Ly
local notation "ξ" => activeJointMeasure g.T g.initial.Lx g.initial.Ly

theorem forwardJetFluxes_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (j : Fin 6) : Integrable (g.forwardJetFluxes L.density j) μ := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hOther := S.remaining_generator_flux_L1_limits hg L
  have hMix := S.associated_mixed_flux_L1_tendsto hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have h (i : Fin 4) : Integrable (g.limitGeneratorFluxes L.density i) ξ := by
    fin_cases i
    · exact hOther.1.1
    · exact hMix.1
    · exact hOther.2.1.1
    · exact hOther.2.2.1
  have hphys (i : Fin 4) : Integrable (fun w : ℝ × (ℝ × ℝ) =>
      g.limitGeneratorFluxes L.density i ((w.1,w.2.1),w.2.2)) μ :=
    e.symm.integrable_comp_of_integrable (h i)
  fin_cases j
  · exact integrable_zero _ _ _
  · exact ((hphys 0).div_const 2).neg
  · exact hphys 3
  · exact (hphys 0).div_const 2
  · exact hphys 1
  · exact (hphys 2).div_const 2

/-- The selected Fourier limit satisfies the weak formulation in the exact
test class extended by the classical-test theorem. The change of measure
only reassociates the same three coordinates. -/
theorem testsPeriodicForward (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    TestsPeriodicForward g.T g.initial.Lx g.initial.Ly L.density g.initial.p
      (g.forwardJetFluxes L.density) := by
  intro φ hφ pφ β β' K hβ hβ' hderiv hT
  have he := S.actual_weak_identity_smooth_periodic hg L φ hφ pφ β β' K hβ hβ' hderiv hT
  let e := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have htime := e.integral_comp' (fun w : ℝ × (ℝ × ℝ) => β' w.1*φ w.2*L.density w)
  change (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity L.density w ∂ξ) =
    ∫ w, β' w.1*φ w.2*L.density w ∂μ at htime
  let H := fun (j : Fin 6) (w : ℝ × (ℝ × ℝ)) =>
    β w.1*spatialTestJet φ j w.2*g.forwardJetFluxes L.density j w
  have hgen : (∫ w, g.limitGeneratorKernel L.density β φ w ∂ξ) =
      ∑ j : Fin 6, ∫ w, H j w ∂μ := by
    have hi (j : Fin 6) : Integrable (H j) μ := by
      have hh := periodicTimeTest_product_integrable _ _ _ _ (S.forwardJetFluxes_integrable hg L j) _
        ((hβ.continuous.comp continuous_fst).mul
          ((spatialTestJet_smooth φ hφ j).continuous.comp continuous_snd))
      convert hh using 1
      funext w
      exact mul_comm _ _
    have hconv := e.integral_comp' (fun w => ∑ j : Fin 6, H j w)
    change (∫ w : (ℝ × ℝ) × ℝ, ∑ j : Fin 6, H j (w.1.1,(w.1.2,w.2)) ∂ξ) =
      (∫ w, ∑ j : Fin 6, H j w ∂μ) at hconv
    rw [← integral_finsetSum Finset.univ (fun j _ => hi j),← hconv]
    apply integral_congr_ae
    exact ae_of_all _ (g.limitGeneratorKernel_eq_jet_sum L.density β φ)
  have hinit : β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ =
      ∫ z, (β 0*φ z)*g.initial.p z ∂ν := by
    have hc : Continuous (fun z => g.initial.p z*φ z) := g.initial.sp.continuous.mul hφ.continuous
    unfold densityTestPairing
    rw [rectIntegral_eq_product_integral _ _ _ hc,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by ring)
  rw [htime,hgen,hinit] at he
  exact he

/-- The selected limit of the actual Fourier construction obeys the
comparison logarithmic test with its own four fluxes and initial density. -/
theorem actual_weak_conditionalLog_test (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    {d : ℝ → PeriodicLSVCoefficients}
    (p₂ : ClassicalCalibratedPeriodicSolution d g.T g.initial.Lx g.initial.Ly)
    (hj : ContinuousSpatialJet p₂.density g.T g.initial.Lx g.initial.Ly)
    (hD : ∀ t ∈ Icc 0 g.T, Continuous (fun z => p₂.temporalDerivative (t,z)) ∧
      PeriodicXY (fun z => p₂.temporalDerivative (t,z)) g.initial.Lx g.initial.Ly)
    (β : scalarCompactTests) (hβT : β g.T=0) :
    periodicForwardPairing g.T g.initial.Lx g.initial.Ly L.density g.initial.p
      (g.forwardJetFluxes L.density)
      (fun w => deriv (β : ℝ → ℝ) w.1*p₂.conditionalLog w+β w.1*p₂.conditionalLogTimeDerivative w)
      (fun j w => β w.1*spatialTestJet (fun z => p₂.conditionalLog (w.1,z)) j w.2)
      (fun z => β 0*p₂.conditionalLog (0,z))=0 := by
  have hp := (DufetelleMath.MathematicalFinance.fourier_limit_entropy_admissibility S hg L).1.integrable (by norm_num)
  have hp₀ : Integrable g.initial.p ν :=
    continuous_rect_integrable _ _ (fun x y => g.initial.p (x,y)) g.initial.sp.continuous
  exact p₂.weak_conditionalLog_test g.positive_T.le g.initial.hLx g.initial.hLy hj hD
    (S.testsPeriodicForward hg L) hp hp₀ (S.forwardJetFluxes_integrable hg L) β hβT

end LSV.ClassicalSelectedFiniteDensitySequence
