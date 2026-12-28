/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRepairedField
import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw

/-! The first moment of the identified path law pays for all reconstructed coefficients. -/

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

variable {hT : 0 ≤ T} {P : ProbabilityMeasure (Path T)}

theorem cirOccupation_positive
    (hp : ∀ᵐ w ∂(P : Measure (Path T)), ∀ t, 0 < (w t).2) :
    ∀ᵐ z ∂occupation T hT P, 0 < z.2.2 := by
  refine Measure.ae_compProd_of_ae_ae
    (measurableSet_lt measurable_const measurable_snd.snd) (ae_of_all _ fun s => ?_)
  exact ae_map_iff (ContinuousMap.measurable_eval (scalarTimeClamp T hT s)).aemeasurable
    (measurableSet_lt measurable_const measurable_snd) |>.mpr (hp.mono fun _ hw => hw _)

theorem cirOccupation_integrable {m : Icc (0 : ℝ) T → Measure State} (hm : HasCIRSpaceTimeLaw m)
    (he : ∀ t, (P : Measure (Path T)).map (fun w => w t) = m t) :
    Integrable (fun z : SpTime => |z.2.2|) (occupation T hT P) := by
  have hi := hm.2.2.1 1
  simp only [pow_one] at hi
  refine (Measure.integrable_compProd_iff (continuous_snd.snd.abs : Continuous (fun z : SpTime => |z.2.2|)).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun s => ?_,?_⟩
  · change Integrable (fun z : State => |z.2|)
      ((P : Measure (Path T)).map (fun w => w (scalarTimeClamp T hT s)))
    rw [he]
    exact hi.1 _
  · have hc := hi.2.comp (scalarTimeClamp T hT).continuous
    change Integrable (fun s => ∫ z : State, ‖|z.2|‖
      ∂(P : Measure (Path T)).map (fun w => w (scalarTimeClamp T hT s))) (compactTimeMeasure T)
    simp only [he, Real.norm_eq_abs, abs_abs]
    exact hc.integrableOn_Icc

namespace IsCIRFrozenField

variable (h : IsCIRFrozenField ν rate ξ A C a ρ)
include h

theorem integrable {μ : Measure SpTime} [IsFiniteMeasure μ]
    (hp : ∀ᵐ z ∂μ, 0 < z.2.2)
    (hi : Integrable (fun z : SpTime => |z.2.2|) μ) (hξ : 0 < ξ) (hf : IsCIRBoundedField A C) :
    (∀ i, Integrable (h.field.drift i) μ) ∧ (∀ i, Integrable (h.field.covariance i) μ) := by
  have hy : Integrable (fun z : SpTime => z.2.2) μ :=
    hi.mono' measurable_snd.snd.aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)
  have hv : Integrable (cirRepairedVariance a) μ := by
    obtain ⟨K,hK⟩ := h.bounded
    refine (hi.const_mul K).mono' h.variance_measurable.aestronglyMeasurable (hp.mono fun z hz => ?_)
    rw [cirRepairedVariance,Real.norm_eq_abs,abs_mul,repairFactor_eq _ hz,abs_of_pos (h.positive _)]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  have hc : Integrable (h.field.covariance 1) μ := by
    obtain ⟨N,hN⟩ := hf.2.2.2
    refine (hi.const_mul N).mono' (h.field.covariance_measurable 1).aestronglyMeasurable
      (hp.mono fun z hz => ?_)
    change ‖ρ (z.1,z.2.1)*Real.sqrt (cirRepairedVariance a z)*Real.sqrt (cirRepairedVolOfVol ξ z)‖ ≤ _
    rw [h.covariance hξ z hz,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hN _ _) (abs_nonneg _)
  constructor
  · intro i
    fin_cases i
    · exact hv.neg.div_const 2
    · exact ((integrable_const ν).sub (hy.const_mul rate)).const_mul (ξ^2/2)
  · intro i
    fin_cases i
    · exact hv
    · exact hc
    · exact (hy.const_mul (ξ^2)).congr (hp.mono fun z hz =>
        congrArg (ξ^2*·) (repairFactor_eq _ hz).symm)

end IsCIRFrozenField
end DufetelleMath.MathematicalFinance
