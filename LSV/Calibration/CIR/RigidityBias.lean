/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityCovariance
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Biased draws in a mixture of conditional laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}


open ProbabilityTheory
variable {Y : Measure α} [IsProbabilityMeasure Y] {κ σ : Kernel α ℝ}
  [IsMarkovKernel κ] [IsMarkovKernel σ] {m : α → ℝ}


structure Bias (K S : Measure ℝ) (M : ℝ) : Prop where
  lives : Lives K
  positive : 0 < M
  law : tilt K id = ENNReal.ofReal M • S

namespace Bias
variable {M : ℝ} (h : Bias K S M)

include h in
theorem biased : Lives S := by
  have he : Lives (tilt K id) := (withDensity_absolutelyContinuous _ _).ae_le h.lives
  rw [h.law] at he
  unfold Lives at he ⊢
  rw [ae_iff,Measure.smul_apply,smul_eq_mul] at he
  exact ae_iff.mpr ((mul_eq_zero.mp he).resolve_left (ENNReal.ofReal_pos.mpr h.positive).ne')

include h in
theorem orientation [IsProbabilityMeasure K] [IsProbabilityMeasure S] :
    tilt (S.prod K) leftShare + tilt (K.prod S) leftShare = S.prod K := by
  have he : (tilt K id).prod S = S.prod (tilt K id) := by
    rw [h.law,Measure.prod_smul_left,Measure.prod_smul_right]
  have hw : tilt (K.prod S) leftShare = tilt (S.prod K) rightShare := by
    rw [← first_product h.lives,← second_product h.lives,he]
  rw [hw,shares h.biased h.lives]

end Bias

section
variable {β : Type*} [MeasurableSpace β] (T : Kernel α β) {f : β → ℝ} {E : Set β}

omit [IsProbabilityMeasure Y] in
theorem tilt_mixture (Y : Measure α) (hf : Measurable f) (hE : MeasurableSet E) :
    tilt (Y.bind T) f E = ∫⁻ z, tilt (T z) f E ∂Y := by
  simp only [tilt,withDensity_apply _ hE,← lintegral_indicator hE]
  exact Measure.lintegral_bind T.measurable.aemeasurable
    (hf.ennreal_ofReal.indicator hE).aemeasurable

theorem tilt_meas (hf : Measurable f) (hE : MeasurableSet E) :
    Measurable (fun z => tilt (T z) f E) := by
  simp only [tilt,withDensity_apply _ hE,← lintegral_indicator hE]
  exact (Measure.measurable_lintegral (hf.ennreal_ofReal.indicator hE)).comp T.measurable

end

omit [IsProbabilityMeasure Y] in
theorem mixture_orientation (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) :
    tilt (Y.bind (σ.prod κ)) leftShare + tilt (Y.bind (κ.prod σ)) leftShare =
      Y.bind (σ.prod κ) := by
  ext E he
  rw [Measure.add_apply,tilt_mixture _ _ left_meas he,tilt_mixture _ _ left_meas he,
    ← lintegral_add_left (tilt_meas _ left_meas he),Measure.bind_apply he (σ.prod κ).measurable.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  simp only [Kernel.prod_apply,← Measure.add_apply,hz.orientation]


end Rigidity

end
end LSV.Calibration.CIR
