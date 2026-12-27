/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Curve

/-!
# First derivative of the partition by simultaneous control of the two tangent bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

theorem increment_limit (x : ℝ) (a : ℝ → ℝ)
    (ht : Tendsto a (𝓝[≠] x) (𝓝 x)) :
    Tendsto (fun z => C.increment x z (a z)/(z-x)) (𝓝[≠] x) (𝓝 (C.grad x)) := by
  obtain ⟨K,hK,h⟩ := C.bound
  have H := C.var x
  obtain ⟨B,b,hB,hb,he⟩ := H.envelope H.psi (C.S x).admissible
  have hi := ((HestonPreparation.gamma_scaled_integrable _ _ (C.S x).shape hb).const_mul
    B).mul_const K
  unfold increment grad
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun z => ((C.integrable x z (a z)).div_const _).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [ht.eventually he,self_mem_nhdsWithin] with z hz hne
    have hn : z ≠ x := hne
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [mul_div_assoc,Real.norm_eq_abs,abs_mul,abs_of_pos ((C.S (a z)).u_pos hy),abs_div]
    refine mul_le_mul ?_ ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mpr
      (C.lip h x z hy)) (by positivity) (by change 0 < y at hy; positivity)
    exact (mul_le_of_le_one_left ((C.S (a z)).raw_pos _ hy).le (C.S (a z)).L_le_one).trans (hz y hy)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hu := (H.scale.tendsto.mul (H.raw_limit H.psi y hy)).comp ht
  have hv := hasDerivAt_iff_tendsto_slope.mp (C.deriv x y hy)
  simp_rw [mul_div_assoc]
  exact (hu.mul hv).congr' (Eventually.of_forall fun z => by
    simp only [slope_def_field,Function.comp_apply,Slice.u])

theorem differential (x : ℝ) : HasDerivAt C.Ψ (C.grad x) x := by
  have hl := C.increment_limit x (fun _ => x) tendsto_const_nhds
  have hu := C.increment_limit x id nhdsWithin_le_nhds
  have h₁ := hl.min hu
  have h₂ := hl.max hu
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun z => (C.squeeze_div x z).1)
      (fun z => (C.squeeze_div x z).2))

end Curve

end
end LSV.Calibration.CIR
