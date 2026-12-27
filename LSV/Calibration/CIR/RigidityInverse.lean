/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityBias

/-!
# Recovering the ordinary law and its mean from the biased law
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


namespace Bias
variable {M N : ℝ} {K' : Measure ℝ} (h : Bias K S M)

include h in
theorem invert : ENNReal.ofReal M • tilt S (fun x => x⁻¹) = K := by
  unfold tilt
  rw [← withDensity_smul_measure,← h.law,tilt,← withDensity_mul K
    measurable_id.ennreal_ofReal (show Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) by fun_prop)]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [h.lives] with x hx
  rw [Pi.mul_apply,Pi.one_apply,id_eq,← ENNReal.ofReal_mul hx.le,
    mul_inv_cancel₀ hx.ne',ENNReal.ofReal_one]

include h in
theorem identify [IsProbabilityMeasure K] [IsProbabilityMeasure K'] (h' : Bias K' S N) :
    K = K' ∧ M = N := by
  let c := tilt S (fun x => x⁻¹) univ
  have he : ENNReal.ofReal M * c = 1 := by
    simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,c] using
      congrArg (fun μ : Measure ℝ => μ univ) h.invert
  have he' : ENNReal.ofReal N * c = 1 := by
    simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,c] using
      congrArg (fun μ : Measure ℝ => μ univ) h'.invert
  have hc : c ≠ 0 := by intro hz; simp [hz] at he
  have hf : c ≠ ⊤ := by
    intro ht
    rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr h.positive).ne'] at he
    exact ENNReal.one_ne_top he.symm
  have hm := (ENNReal.mul_left_inj hc hf).mp (he.trans he'.symm)
  exact ⟨h.invert.symm.trans (by rw [hm,h'.invert]),
    (ENNReal.ofReal_eq_ofReal_iff h.positive.le h'.positive.le).mp hm⟩

end Bias

end Rigidity

end
end LSV.Calibration.CIR
