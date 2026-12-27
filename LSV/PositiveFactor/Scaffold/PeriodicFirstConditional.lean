/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveEnergyAssembly
import LSV.PositiveFactor.Scaffold.CommonLaw
import LSV.Heston.Limits.PathTightness

/-! general positive factor, on the selected G0 family. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.periodic_conditional_first_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily a.T_pos 1 (by norm_num) (clippedInitialLaw law n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let g := d.classicalScalarCurve a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
        let L := F.limit k
        let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
        let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
        ∀ᵐ t ∂activeTimeMeasure a.T,
          let p := fun z => L.density (t,z)
          let V := fun z => g.timeV (t,z)
          let q := fun x => g.q (t,x)
          let M := Calibration.conditionalMoment (ν := ψ) p V q
          let K := fun x => M x*Calibration.conditionalMoment (ν := ψ) p (fun z => (V z)⁻¹) q x-1
          Integrable (fun z => (V z/M z.1)^(1 : ℝ)*p z) (ϕ.prod ψ) ∧
          Integrable (fun z => ((V z/M z.1)⁻¹)^(1 : ℝ)*p z) (ϕ.prod ψ) ∧
          (∫ z, (V z/M z.1)^(1 : ℝ)*p z ∂ϕ.prod ψ) ≤ B ∧
          (∫ z, ((V z/M z.1)⁻¹)^(1 : ℝ)*p z ∂ϕ.prod ψ) ≤ B ∧
          (∀ᵐ x ∂ϕ, 0 ≤ K x) ∧
          Integrable (fun x => q x*(1+K x)^(1 : ℝ)) ϕ ∧
          Integrable (fun x => q x*(K x)^(1 : ℝ)) ϕ ∧
          (∫ x, q x*(1+K x)^(1 : ℝ) ∂ϕ) ≤ B ∧
          (∫ x, q x*(K x)^(1 : ℝ) ∂ϕ) ≤ B := by
  intro G
  obtain ⟨β,hβ,_,hβν⟩ := common_exponent P.nu P.gamma P.omega P.gamma_nonneg P.omega_nonneg P.threshold
  obtain ⟨u,v,huv,hu,hv⟩ := positive_conditional_holder P.nu P.gamma P.omega β
    (by linarith [P.nu_gt_one]) P.gamma_nonneg P.omega_nonneg hβ hβν
  have hu' : u*P.omega < P.nu := by
    have h := mul_nonneg (sub_nonneg.mpr hβ.le) (mul_nonneg huv.pos.le P.omega_nonneg)
    nlinarith only [hu,h]
  have hv' : v*P.gamma < P.nu := by
    have h := mul_nonneg (sub_nonneg.mpr hβ.le) (mul_nonneg huv.symm.pos.le P.gamma_nonneg)
    nlinarith only [hv,h]
  obtain ⟨U,hU,hP⟩ := F.periodic_variance_power_tail law I hDer u huv.pos.le hu'
  obtain ⟨N,hN,hN₀⟩ := F.periodic_inverse_variance_power_tail law I hDer v huv.symm.pos.le hv'
  refine ⟨U^(1/u)*N^(1/v),mul_nonneg (Real.rpow_nonneg hU _) (Real.rpow_nonneg hN _),?_⟩
  intro n Q d E
  obtain ⟨jp,hjp⟩ := hP n
  obtain ⟨jm,hjm⟩ := hN₀ n
  refine ⟨max jp jm,?_⟩
  intro j hj k g L ϕ ψ
  exact positive_periodic_conditional_budgets d a.T_pos (clippedInitialLaw law n) k
    1 u v U N le_rfl huv hU hN
    (by simpa only [one_mul, Q, d, k, PositiveInput.coefficients] using hjp j ((le_max_left _ _).trans hj))
    (by simpa only [one_mul, Q, d, k, PositiveInput.coefficients] using hjm j ((le_max_right _ _).trans hj))

end
end LSV.PositiveFactor.Scaffold
