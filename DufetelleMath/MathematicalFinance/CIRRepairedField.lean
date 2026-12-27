/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInteriorPrices
import LSV.PositiveFactor.Scaffold.PhysicalSDEAssembly
import LSV.Heston.Model.PhysicalCoefficients
import LSV.PlanarBorelGeneratorMartingale

/-! Reconstruction coefficients for the frozen market on the positive half-plane. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open LSV.HestonPreparation LSV.PositiveFactor.Scaffold
open scoped NNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

local notation "State" => (ℝ × ℝ)
local notation "SpTime" => (ℝ × State)
variable {ν rate ξ T : ℝ} {A C : ℝ → ℝ → ℝ} {a ρ : ℝ × ℝ → ℝ}

/-- Factorization of both scalar coefficients, with the normalization of the
CIR factor absorbed in the variance. The same fields are used at every date. -/
structure IsCIRFrozenField (ν rate ξ : ℝ) (A C : ℝ → ℝ → ℝ)
    (a ρ : ℝ × ℝ → ℝ) : Prop where
  variance : ∀ t x, a (t,x) = rate/ν*A t x
  product : ∀ t x, C t x = ρ (t,x)*ξ*Real.sqrt (a (t,x))
  measurable : Measurable a
  correlation : Measurable ρ
  positive : ∀ z, 0 < a z
  bounded : ∃ K : ℝ, ∀ z, a z ≤ K
  strict : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z, |ρ z| ≤ r
  regular : ∃ L K : ℝ≥0, ∀ t : ℝ, LipschitzWith L (fun x => a (t,x)) ∧
    LipschitzWith K (fun x => ρ (t,x))
  lower : ∃ m : ℝ, 0 < m ∧ ∀ z, m ≤ a z

/-- Only the variance coefficients need extension away from positive factors. -/
noncomputable def cirRepairedVariance (a : ℝ × ℝ → ℝ) (z : SpTime) :=
  a (z.1,z.2.1)*repairFactor z.2.2

noncomputable def cirRepairedVolOfVol (ξ : ℝ) (z : SpTime) :=
  ξ^2*repairFactor z.2.2

noncomputable def cirAffineFactorDrift (ν rate ξ : ℝ) (z : SpTime) :=
  ξ^2/2*(ν-rate*z.2.2)

namespace IsCIRFrozenField

variable (h : IsCIRFrozenField ν rate ξ A C a ρ)
include h

theorem variance_measurable : Measurable (cirRepairedVariance a) :=
  (h.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (repairFactor_measurable.comp measurable_snd.snd)

theorem corr_measurable : Measurable (fun z : SpTime => ρ (z.1,z.2.1)) :=
  h.correlation.comp (measurable_fst.prodMk measurable_snd.fst)

theorem corr_bound (z : ℝ × ℝ) : |ρ z| ≤ 1 :=
  (h.strict.choose_spec.2.2 z).trans h.strict.choose_spec.2.1.le

omit h in
theorem factor_measurable (ξ : ℝ) : Measurable (cirRepairedVolOfVol ξ) :=
  measurable_const.mul (repairFactor_measurable.comp measurable_snd.snd)

omit h in
theorem drift_measurable (ν rate ξ : ℝ) : Measurable (cirAffineFactorDrift ν rate ξ) :=
  measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_snd.snd))

noncomputable def field :=
  positivePhysicalField (cirRepairedVariance a) (cirRepairedVolOfVol ξ)
    (cirAffineFactorDrift ν rate ξ) (fun z => ρ (z.1,z.2.1))
    h.variance_measurable (factor_measurable ξ) (drift_measurable ν rate ξ) h.corr_measurable

theorem covariance (hξ : 0 < ξ) (z : SpTime) (hz : 0 < z.2.2) :
    ρ (z.1,z.2.1)*Real.sqrt (cirRepairedVariance a z)*Real.sqrt (cirRepairedVolOfVol ξ z) =
      C z.1 z.2.1*z.2.2 := by
  rw [cirRepairedVariance, cirRepairedVolOfVol, repairFactor_eq _ hz, h.product,
    Real.sqrt_mul (h.positive _).le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hξ.le]
  calc
    _ = ρ (z.1,z.2.1)*ξ*Real.sqrt (a (z.1,z.2.1))*Real.sqrt z.2.2^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hz.le]

theorem generator (hξ : 0 < ξ) (hf : IsCIRBoundedField A C)
    (φ : State → ℝ) (z : SpTime) (hz : 0 < z.2.2) :
    h.field.generator φ z = (cirPlanarField ν rate ξ hf).generator φ z := by
  have he (i) : h.field.drift i z = (cirPlanarField ν rate ξ hf).drift i z := by
    fin_cases i
    · change -(a (z.1,z.2.1)*repairFactor z.2.2)/2 = -(rate*z.2.2/ν)*(A z.1 z.2.1/2)
      rw [repairFactor_eq _ hz,h.variance]
      ring
    · rfl
  have hc (i) : h.field.covariance i z = (cirPlanarField ν rate ξ hf).covariance i z := by
    fin_cases i
    · change a (z.1,z.2.1)*repairFactor z.2.2 = rate*z.2.2/ν*A z.1 z.2.1
      rw [repairFactor_eq _ hz,h.variance]
      ring
    · exact h.covariance hξ z hz
    · exact congrArg (ξ^2*·) (repairFactor_eq _ hz)
  rw [PlanarCoefficientField.generator_formula, PlanarCoefficientField.generator_formula]
  simp only [he,hc]

theorem martingale (hξ : 0 < ξ) {hT : 0 ≤ T} {R : Measure (Path T)}
    (hR : IsCIRInteriorLaw hT ξ ν rate A C R)
    (φ : State → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Martingale (h.field.pathGeneratorCompensated φ T hT) (planarNaturalPathFiltration T) R := by
  obtain ⟨hf,hm⟩ := hR.2.2
  refine (hm φ ⟨hd,hc⟩).1.congr (fun t => planarPathPast_stronglyMeasurable_of_measurable t _
    (h.field.pathGeneratorCompensated_measurable φ hd T hT t)
    (h.field.pathGeneratorCompensated_past φ T hT t)) ?_
  intro t
  refine hR.2.1.mono fun w hw => ?_
  unfold PlanarCoefficientField.pathGeneratorCompensated planarPathCoefficientIntegral
  exact congrArg (_ - ·) (integral_congr_ae (ae_of_all _ fun s =>
    (h.generator hξ hf φ (s,w (scalarTimeClamp T hT s)) (hw _)).symm))

end IsCIRFrozenField
end DufetelleMath.MathematicalFinance
