/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InverseMoments

/-!
# An explicit uniform estimate for the weighted inverse moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)


variable {p : ℝ}

include H in
theorem mellin_value (hp : 0 < p) (hp' : p < ν) :
    (∫ y, y^(-p) ∂η)*Gamma p = ∫ s, s^(p-1)*laplace η s ∂ray := by
  have hy := H.positive
  let F (z : ℝ × ℝ) := z.2^(p-1)*exp (-(z.1*z.2))
  have hm : Measurable F := by unfold F; fun_prop
  have ha : ∀ᵐ y ∂η, Integrable (fun s => F (y,s)) ray := by
    filter_upwards [hy] with y h
    exact gamma_scaled_integrable _ _ hp h
  have hx : (fun y => ∫ s, ‖F (y,s)‖ ∂ray) =ᵐ[η] fun y => y^(-p)*Gamma p := by
    filter_upwards [hy] with y h
    rw [rpow_neg h.le,← inv_rpow h.le,← one_div,← integral_rpow_mul_exp_neg_mul_Ioi hp h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    exact Real.norm_of_nonneg (by dsimp only [F]; positivity)
  have hz : (fun s => ∫ y, ‖F (y,s)‖ ∂η) =ᵐ[ray] fun s => s^(p-1)*laplace η s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    unfold laplace
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (by
      dsimp only [F]; positivity))

  have hi := ((H.inverse_moment hp.le).mpr hp').mul_const (Gamma p)
  have hj : Integrable F (η.prod ray) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ha,hi.congr hx.symm⟩
  rw [← integral_mul_const,← integral_congr_ae hx,← integral_congr_ae hz]
  exact integral_integral_swap hj.norm

def small (p : ℝ) := ∫ s in Ioc (0:ℝ) 1, s^(p-1)
def large (ν p : ℝ) := ∫ s in Ioi (1:ℝ), s^(p-ν-1)

include H in
theorem mellin_upper (hp : 0 < p) (hp' : p < ν) :
    (∫ y, y^(-p) ∂η)*Gamma p ≤ small p + c^(-ν)*large ν p := by
  have hu := (mellin_iff hp H.positive).mp ((H.inverse_moment hp.le).mpr hp')
  change IntegrableOn (fun s => s^(p-1)*laplace η s) (Ioi 0) at hu
  have h₁ := hu.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have h₂ := hu.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [H.mellin_value hp hp',ray,← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (show Disjoint (Ioc (0:ℝ) 1) (Ioi 1) from disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h')
      measurableSet_Ioi h₁ h₂]
  apply add_le_add
  · have hj : IntegrableOn (fun s : ℝ => s^(p-1)) (Ioc 0 1) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff (s := p-1) one_pos).mpr (by linarith)
    refine integral_mono_ae h₁ hj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply mul_le_of_le_one_right (rpow_nonneg hs.1.le _)
    exact (H.bounds hs.1).2.trans (rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (mul_nonneg H.scale.le hs.1.le)) (neg_nonpos.mpr H.shape.le))
  rw [large,← integral_const_mul]
  have hj := (integrableOn_Ioi_rpow_iff (s := p-ν-1) one_pos).mpr (by linarith)
  refine integral_mono_ae h₂ (hj.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' := zero_lt_one.trans (show 1 < s from hs)
  rw [← laplace_tail_power_factorization c ν p s H.scale hs',mul_rpow H.scale.le hs'.le]
  exact mul_le_mul_of_nonneg_left (H.upper_tail hs') (by positivity)

end Transition

end
end LSV.Calibration.CIR
