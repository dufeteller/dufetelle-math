/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLowerFluxBudgets

/-! The additional factor-score test at the heavy CIR weight. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

/-- The heavy factor score is (1/(1+y)). Its normalized multiplier
(sqrt y/(1+y)) costs at most one half of the density norm. -/
theorem cirHeavyVerticalScore_factor_bound {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.sqrt y/(1+y) ∧ Real.sqrt y/(1+y) ≤ 1/2 := by
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  nlinarith only [sq_nonneg (Real.sqrt y-1), Real.sq_sqrt hy]

/-- Pairing the vertical current with the heavy factor-score correction
uses a prescribed part of the vertical energy and costs only mass. -/
theorem cirHeavyVerticalScore_energy_bound {ν rate : ℝ}
    (hν : 1 < ν) (j ξ : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    {ε : ℝ} (hε : 0 < ε)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j true)) :
    let μ := cirEnergyMeasure ν rate j true
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    |∫ z, (ξ^2/2*Y z)*((1+z.2)⁻¹*Real.sqrt z.2*S z) ∂μ| ≤
      ε*‖Y‖^2+(ξ^4/(64*ε))*‖S‖^2 := by
  intro μ S Y
  let b (z : ℝ × ℝ) := (ξ^2/2)*(Real.sqrt z.2/(1+z.2))
  have hb : AEStronglyMeasurable b μ := by
    apply Measurable.aestronglyMeasurable
    unfold b
    fun_prop
  have hB : ∀ᵐ z ∂μ, |b z| ≤ ξ^2/4 := by
    filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j true] with z hz
    have h := cirHeavyVerticalScore_factor_bound hz.le
    rw [show b z = ξ^2/2*(Real.sqrt z.2/(1+z.2)) from rfl,
      abs_of_nonneg (mul_nonneg (by positivity) h.1)]
    exact (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq (by ring)
  have he : (fun z => (ξ^2/2*Y z)*((1+z.2)⁻¹*Real.sqrt z.2*S z)) =
      fun z => b z*Y z*S z := by
    funext z
    dsimp [b]
    rw [div_eq_mul_inv]
    ring
  have hSq (v : Lp ℝ 2 μ) : (∫ z, (v z)^2 ∂μ) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [pow_two])
  have h := abs_integral_bounded_pivot_pairing_le Y S hb hB hε
  rw [hSq, hSq] at h
  rw [he]
  exact h.trans_eq (by ring)

end DufetelleMath.MathematicalFinance
