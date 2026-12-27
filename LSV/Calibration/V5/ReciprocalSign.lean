/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalIto

/-!
# Reflection of a Brownian input and of actual stochastic integrals
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh



open OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W k u : Icc (0:ℝ) d.T → Ω → ℝ}
  {X M N : Ω → C(Icc (0:ℝ) d.T,ℝ)} {L : Ω → Icc (0:ℝ) d.T}


omit [IsProbabilityMeasure μ] in
theorem reflect_brownian (h : FiniteHorizonBrownian d.T hT.le μ ℱ W) :
    FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => -W t w) := by
  refine ⟨fun t => (h.stronglyAdapted t).neg, h.continuous_ae.mono (fun _ hw => hw.neg),
    h.zero_ae.mono (fun _ hw => by simp only [hw,neg_zero]),?_,?_⟩
  · intro s t hst
    rw [show (fun w => -W t w- -W s w) = -(fun w => W t w-W s w) by
      funext w
      simp only [Pi.neg_apply,neg_sub_neg,neg_sub]]
    simpa only [neg_zero] using gaussianReal_neg (h.increment_law s t hst)
  intro s t hst
  have hh : (fun w => -W t w- -W s w) = fun w => -(W t w-W s w) := by
    funext w
    ring
  rw [hh]
  exact indep_of_indep_of_le_right (h.increment_indep s t hst)
    (comap_measurable (fun w => W t w-W s w)).neg.comap_le

variable {F θ : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem grid (h : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F J) :
    d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ (fun t w => -W t w)
      θ (fun x w => -F x w) J := by
  obtain ⟨C,hC⟩ := h.integrand_bounded
  obtain ⟨H,D,hD,ha,hb,hf,hj⟩ := h.approximation
  refine ⟨h.integrand_measurable.neg,⟨C,fun x w => by rw [abs_neg]; exact hC x w⟩,
    h.integral_memLp,fun n k w => -H n k w,D,hD,fun n k => (ha n k).neg,
    fun n k w => by rw [abs_neg]; exact hb n k w,?_,?_⟩
  · simpa only [uniformStepField,neg_sub_neg,sub_sq_comm] using hf
  have he (n t w) : elementaryMartingaleProcess (fun s z => -W s z)
      (d.scalarNormalizationGrid hT.le n) (fun k z => -H n k z) (n+1) t w =
      elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1) t w := by
    apply Finset.sum_congr rfl
    intro k _
    unfold elementaryMartingaleSegment
    ring
  simpa only [he] using hj

omit [IsProbabilityMeasure μ] in
theorem finite (h : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ F J) :
    d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ (fun t w => -W t w)
      θ (fun x w => -F x w) J := by
  obtain ⟨f,j,hf,ha,he,hj⟩ := h.approximation
  refine ⟨h.integrand_measurable.neg,h.integrand_memLp.neg,h.integral_memLp,
    fun n x w => -f n x w,j,fun n => grid (hT := hT) (hf n),ha,?_,hj⟩
  simpa only [neg_sub_neg,sub_sq_comm] using he

omit [IsProbabilityMeasure μ] in
theorem reflect (h : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W F N) :
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => -W t w)
      (fun x w => -F x w) N := by
  obtain ⟨σ,hs,hm,he,hi⟩ := h
  refine ⟨σ,hs,hm,he,hi.measurable_integral,hi.integral_adapted,hi.integral_martingale,
    fun n => finite (hT := hT) (hi.integral_property n),?_⟩
  simpa only [neg_sq] using hi.integral_compensator

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
