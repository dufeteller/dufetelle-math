/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Radial
import LSV.Calibration.CIR.Mean

/-!
# Continuity and integrability of the radial budget of a reconstructed fibre
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice)

def moment (p : ℝ) := ∫ y, y^p*S.u y ∂ray

theorem power_integrable {p : ℝ} (hp : 0 < S.ν+p) :
    Integrable (fun y => y^p*S.u y) ray := by
  obtain ⟨B,hB⟩ := S.upper S.admissible
  have hi := HestonPreparation.gamma_scaled_integrable _ _ hp (inv_pos.mpr S.thermal)
  refine ((hi.const_mul (exp (B/S.τ))).const_mul S.L).mono'
    ((measurable_id.pow_const p).mul S.measurable_u).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  rw [Real.norm_of_nonneg (mul_pos (rpow_pos_of_pos hy _) (S.u_pos hy)).le,u,
    mul_left_comm _ S.L,raw,← mul_assoc (y^p),← rpow_add hy,
    show p+(S.ν-1) = S.ν+p-1 by ring,mul_left_comm (exp (B/S.τ)),← exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by positivity)) S.L_pos.le
  exact (hB y hy).trans_eq (by ring)

theorem radial {α b : ℝ} (ha : α < S.ν) (hb : 0 < b) :
    Integrable (S.budget α b) ray ∧ S.total α b = 1 + S.moment (-α) + S.moment b := by
  have hn := S.shape
  have hi := S.power_integrable (p := -α) (by linarith)
  have hj := S.power_integrable (p := b) (by positivity)
  have he : S.budget α b = fun y => S.u y + y^(-α)*S.u y + y^b*S.u y := by
    funext y
    unfold budget Weighted.R
    ring
  rw [total,he,integral_add (S.integrable.fun_add hi) hj,integral_add S.integrable hi,S.probability]
  exact ⟨(S.integrable.add hi).add hj,rfl⟩

end Slice

namespace Variation
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {S : X → Slice} {x : X} (H : Variation S x)

include H in
theorem moment {p : ℝ} (hp : 0 < (S x).ν+p) :
    ContinuousAt (fun z => (S z).moment p) x := by
  obtain ⟨A,a,hA,ha,he⟩ := H.envelope H.psi (S x).admissible
  have hi := (HestonPreparation.gamma_scaled_integrable _ _ hp ha).const_mul A
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun z => ((measurable_id.pow_const p).mul
      (S z).measurable_u).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [he] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    rw [Real.norm_of_nonneg (mul_pos (rpow_pos_of_pos hy _) ((S z).u_pos hy)).le]
    have hu := mul_le_of_le_one_left ((S z).raw_pos (S z).psi hy).le (S z).L_le_one
    apply (mul_le_mul_of_nonneg_left (hu.trans (hz y hy)) (rpow_nonneg hy.le p)).trans_eq
    rw [mul_left_comm _ A,← mul_assoc (y^p),← rpow_add hy]
    ring_nf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact tendsto_const_nhds.mul (H.scale.tendsto.mul (H.raw_limit H.psi y hy))

end Variation
end
end LSV.Calibration.CIR
