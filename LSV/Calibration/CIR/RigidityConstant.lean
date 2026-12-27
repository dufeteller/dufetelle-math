/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityRectangle
import LSV.Calibration.CIR.RigidityVariance

/-!
# Constancy of the biased conditional law in the entire mixture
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


omit [IsProbabilityMeasure Y] [IsMarkovKernel κ] in
theorem finite_weight (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) (hi : Integrable id (Y.bind κ)) :
    IsFiniteMeasure (tilt Y m) := by
  have he : tilt Y m univ = tilt (Y.bind κ) id univ := by
    rw [tilt_mixture κ Y measurable_id MeasurableSet.univ]
    rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lintegral_congr_ae
    filter_upwards [h] with z hz
    rw [hz.law,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  refine ⟨?_⟩
  rw [he,tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hn : Lives (Y.bind κ) := (Measure.ae_comp_iff (by measurability)).mpr
    (h.mono fun _ hz => hz.lives)
  exact (hasFiniteIntegral_iff_ofReal (show 0 ≤ᵐ[Y.bind κ] id from hn.mono fun _ hz => hz.le)).mp hi.2

theorem Covariance.constant_biased (hv : Covariance Y κ σ)
    (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) (hi : Integrable id (Y.bind κ))
    (hm : Measurable m) :
    ∀ᵐ z ∂Y, σ z = Y.bind σ := by
  have := finite_weight h hi
  have ha {E : Set ℝ} (he : MeasurableSet E) : ∀ᵐ z ∂tilt Y m, σ z E = (Y.bind σ) E :=
    variance_zero (σ.measurable_coe he) (fun _ => measure_lt_top _ _) (measure_ne_top _ _)
      (hv.first_moment h hi hm he) (hv.second_moment h hi hm he)
  have he : (tilt Y m) ⊗ₘ σ = (tilt Y m) ⊗ₘ Kernel.const α (Y.bind σ) := by
    apply Measure.ext_prod
    intro E F hE hF
    rw [Measure.compProd_apply_prod hE hF,Measure.compProd_apply_prod hE hF]
    exact lintegral_congr_ae (ae_restrict_of_ae (ha hF))
  have hs := Kernel.ae_eq_of_compProd_eq he
  filter_upwards [(ae_withDensity_iff hm.ennreal_ofReal).mp hs,h] with z hz hb
  exact hz (ENNReal.ofReal_pos.mpr hb.positive).ne'


end Rigidity

end
end LSV.Calibration.CIR
