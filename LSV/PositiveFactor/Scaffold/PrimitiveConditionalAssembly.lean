/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.ConditionalMomentBridge
import LSV.PositiveFactor.Scaffold.PeriodicTwoPowerBudget
import LSV.PositiveFactor.Scaffold.PeriodicConditionalBridge

/-! primitive variance powers on the actual selected periodic family. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.periodic_variance_power_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (q : ℝ) (hq : 0 ≤ q) (hν : q*P.omega < P.nu) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let p := d.periodicEntropyFamilyDensity a.T_pos 1 (by norm_num) (clippedInitialLaw law n) k
        let V := originalVarianceApproximation a.T k d.ell
        ∀ᵐ t ∂compactTimeMeasure a.T,
          Integrable (fun z => (V (t,z))^q*p (t,z)) volume ∧
          (∫ z,(V (t,z))^q*p (t,z) ∂volume) ≤ B := by
  intro G
  have hpos : -P.nu < q*P.mv := by
    linarith [P.nu_gt_one,mul_nonneg hq P.mv_nonneg]
  obtain ⟨U,hU,hP⟩ := F.periodic_signed_moments law I hDer (q*P.mv) hpos
  obtain ⟨N,hN,hN₀⟩ := F.periodic_signed_moments law I hDer (-(q*P.omega)) (by linarith)
  let C := Real.exp (q*(P.logUpper+P.omega+P.mv))
  refine ⟨C*(U+N),by positivity,?_⟩
  intro n Q d
  obtain ⟨jp,hjp⟩ := hP n
  obtain ⟨jm,hjm⟩ := hN₀ n
  refine ⟨max jp jm,?_⟩
  intro j hj k p V
  let ell := originalLogVarianceApproximation d.T k d.ell
  have hm : Measurable ell := ((originalLogVarianceApproximation_properties d.T d.ell
    d.ell_measurable d.ell_subquadratic).1 k).continuous.measurable
  have hf : Measurable (fun w => V w ^ q) := by
    change Measurable (fun w => Real.exp (ell w) ^ q)
    simp_rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact (hm.mul_const q).exp
  exact positive_periodic_two_power_budget d a.T_pos (clippedInitialLaw law n) k
    (q*P.mv) (-(q*P.omega)) C U N (Real.exp_pos _).le
    (fun w => (V w)^q) hf (fun w => Real.rpow_nonneg (Real.exp_pos _).le _)
    (fun w hx hz => F.periodic_variance_power n k w.1 w.2.1 w.2.2 q hx hz hq)
    (hjp j ((le_max_left _ _).trans hj)) (hjm j ((le_max_right _ _).trans hj))

theorem PositiveInput.periodic_inverse_variance_power_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (q : ℝ) (hq : 0 ≤ q) (hν : q*P.gamma < P.nu) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let p := d.periodicEntropyFamilyDensity a.T_pos 1 (by norm_num) (clippedInitialLaw law n) k
        let V := originalVarianceApproximation a.T k d.ell
        ∀ᵐ t ∂compactTimeMeasure a.T,
          Integrable (fun z => (V (t,z))^(-q)*p (t,z)) volume ∧
          (∫ z,(V (t,z))^(-q)*p (t,z) ∂volume) ≤ B := by
  intro G
  have hpos : -P.nu < q*P.mMinus := by
    linarith [P.nu_gt_one,mul_nonneg hq P.mMinus_nonneg]
  obtain ⟨U,hU,hP⟩ := F.periodic_signed_moments law I hDer (q*P.mMinus) hpos
  obtain ⟨N,hN,hN₀⟩ := F.periodic_signed_moments law I hDer (-(q*P.gamma)) (by linarith)
  let C := Real.exp (q*(P.logLower+P.gamma+P.mMinus))
  refine ⟨C*(U+N),by positivity,?_⟩
  intro n Q d
  obtain ⟨jp,hjp⟩ := hP n
  obtain ⟨jm,hjm⟩ := hN₀ n
  refine ⟨max jp jm,?_⟩
  intro j hj k p V
  let ell := originalLogVarianceApproximation d.T k d.ell
  have hm : Measurable ell := ((originalLogVarianceApproximation_properties d.T d.ell
    d.ell_measurable d.ell_subquadratic).1 k).continuous.measurable
  have hf : Measurable (fun w => V w ^ (-q)) := by
    change Measurable (fun w => Real.exp (ell w) ^ (-q))
    simp_rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact (hm.mul_const (-q)).exp
  exact positive_periodic_two_power_budget d a.T_pos (clippedInitialLaw law n) k
    (q*P.mMinus) (-(q*P.gamma)) C U N (Real.exp_pos _).le
    (fun w => (V w)^(-q)) hf (fun w => Real.rpow_nonneg (Real.exp_pos _).le _)
    (fun w hx hz => F.periodic_variance_inverse_power n k w.1 w.2.1 w.2.2 q hx hz hq)
    (hjp j ((le_max_left _ _).trans hj)) (hjm j ((le_max_right _ _).trans hj))

theorem PositiveInput.periodic_conditional_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (β : ℝ) (hβ : 1 < β) (hβν : β*(P.gamma+P.omega) < P.nu) :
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
          Integrable (fun z => (V z/M z.1)^β*p z) (ϕ.prod ψ) ∧
          Integrable (fun z => ((V z/M z.1)⁻¹)^β*p z) (ϕ.prod ψ) ∧
          (∫ z, (V z/M z.1)^β*p z ∂ϕ.prod ψ) ≤ B ∧
          (∫ z, ((V z/M z.1)⁻¹)^β*p z ∂ϕ.prod ψ) ≤ B ∧
          (∀ᵐ x ∂ϕ, 0 ≤ K x) ∧
          Integrable (fun x => q x*(1+K x)^β) ϕ ∧
          Integrable (fun x => q x*(K x)^β) ϕ ∧
          (∫ x, q x*(1+K x)^β ∂ϕ) ≤ B ∧
          (∫ x, q x*(K x)^β ∂ϕ) ≤ B := by
  intro G
  obtain ⟨u,v,huv,hu,hv⟩ := positive_conditional_holder P.nu P.gamma P.omega β
    (by linarith [P.nu_gt_one]) P.gamma_nonneg P.omega_nonneg hβ hβν
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨U,hU,hP⟩ := F.periodic_variance_power_tail law I hDer (β*u)
    (mul_nonneg hβ0 huv.pos.le) (by simpa only [mul_comm] using hu)
  obtain ⟨N,hN,hN₀⟩ := F.periodic_inverse_variance_power_tail law I hDer (β*v)
    (mul_nonneg hβ0 huv.symm.pos.le) (by simpa only [mul_comm] using hv)
  refine ⟨U^(1/u)*N^(1/v),mul_nonneg (Real.rpow_nonneg hU _) (Real.rpow_nonneg hN _),?_⟩
  intro n Q d E
  obtain ⟨jp,hjp⟩ := hP n
  obtain ⟨jm,hjm⟩ := hN₀ n
  refine ⟨max jp jm,?_⟩
  intro j hj k g L ϕ ψ
  exact positive_periodic_conditional_budgets d a.T_pos (clippedInitialLaw law n) k
    β u v U N hβ.le huv hU hN
    (hjp j ((le_max_left _ _).trans hj)) (hjm j ((le_max_right _ _).trans hj))

end
end LSV.PositiveFactor.Scaffold
