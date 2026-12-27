/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.RootWeightedIntegralEstimate
import LSV.ConditionalProbabilityDensity

open MeasureTheory Set Filter
open scoped ENNReal
namespace LSV.FluxEstimates
noncomputable section

-- The difficult range is 0 < beta < 1. No first inverse moment is assumed.
-- All the analytic work is delegated to the existing geometric Holder lemma.
theorem inverse_power_geometric_identity (v β : ℝ) (hv : 0 < v) (hβ : 0 < β) :
    v^(β/(1+β)) * (v^(-β))^(1-β/(1+β)) = 1 := by
  have hd : 1+β ≠ 0 := by positivity
  rw [← Real.rpow_mul hv.le, ← Real.rpow_add hv]
  have he : β/(1+β) + (-β)*(1-β/(1+β)) = 0 := by
    field_simp [hd] <;> ring
  rw [he, Real.rpow_zero]

theorem inverse_power_jensen_from_holder (m b β : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (hβ : 0 < β) (h : 1 ≤ m^(β/(1+β))*b^(1-β/(1+β))) :
    m^(-β) ≤ b := by
  have hd : 1+β ≠ 0 := by positivity
  have he₁ : (β/(1+β))*(1+β) = β := by field_simp [hd]
  have he₂ : (1-β/(1+β))*(1+β) = 1 := by field_simp [hd] <;> ring
  have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) h (by positivity : 0 ≤ 1+β)
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul hm.le, ← Real.rpow_mul hb, he₁, he₂, Real.rpow_one] at hh
  have hp : 0 < m^β := Real.rpow_pos_of_pos hm _
  rw [Real.rpow_neg hm.le, ← one_div]
  apply (div_le_iff₀ hp).2
  simpa [one_div, mul_comm] using hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem probability_inverse_rpow_all (v : Ω → ℝ) (β : ℝ) (hβ : 0 < β)
    [IsProbabilityMeasure μ] (hv : Integrable v μ) (hv0 : ∀ᵐ x ∂μ, 0 < v x)
    (hi : Integrable (fun x => (v x)^(-β)) μ) :
    (∫ x, v x ∂μ)^(-β) ≤ ∫ x, (v x)^(-β) ∂μ := by
  let θ := β/(1+β)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]; apply (div_lt_iff₀ (by positivity : 0 < 1+β)).2; linarith
  have hB0 : ∀ᵐ x ∂μ, 0 ≤ (v x)^(-β) := hv0.mono (fun x hx => Real.rpow_nonneg hx.le _)
  have hh := LSV.integral_weighted_geometric_mean_le v (fun x => (v x)^(-β)) θ
    hθ hθ1 hv hi (hv0.mono (fun _ hx => hx.le)) hB0
  have he : (fun x => (v x)^θ*((v x)^(-β))^(1-θ)) =ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [hv0] with x hx
    exact inverse_power_geometric_identity (v x) β hx hβ
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul] at hh
  exact inverse_power_jensen_from_holder _ _ β (LSV.probability_positive_mean v hv hv0)
    (integral_nonneg_of_ae hB0) hβ hh

-- Copy the existing normalization API, but change the core Jensen theorem.
theorem conditional_inverse_rpow_all (ν : Measure Ω) (p V : Ω → ℝ) (q β : ℝ)
    (hq : 0 < q) (hβ : 0 < β) (hp : Integrable p ν)
    (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν) = q)
    (hV0 : ∀ y, 0 < V y) (hVp : Integrable (fun y => V y*p y) ν)
    (hi : Integrable (fun y => (V y)^(-β)*p y) ν) :
    q*((∫ y, V y*p y ∂ν)/q)^(-β) ≤ ∫ y, (V y)^(-β)*p y ∂ν := by
  let μ' := LSV.normalizedDensityMeasure ν p q
  letI : IsProbabilityMeasure μ' := LSV.normalizedDensity_probability ν p q hq hp hp0 hm
  have hv := LSV.normalizedDensity_integrable_of_weighted ν p q hq hp hp0 V hVp
  have hvi := LSV.normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y => (V y)^(-β)) hi
  have hj := probability_inverse_rpow_all (μ := μ') V β hβ hv (ae_of_all μ' hV0) hvi
  rw [LSV.normalizedDensity_integral ν p q hq hp hp0 V,
    LSV.normalizedDensity_integral ν p q hq hp hp0 (fun y => (V y)^(-β))] at hj
  simpa only [mul_div_cancel₀ _ (ne_of_gt hq)] using mul_le_mul_of_nonneg_left hj hq.le

end
end LSV.FluxEstimates
