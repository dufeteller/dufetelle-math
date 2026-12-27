/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ModelComparison
import LSV.Calibration.V5.MultiplicativeTheorem

/-!
# One-factor Bergomi with a finite positive Borel forward curve
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Bergomi


structure Inputs where
  T : ℝ
  pos : 0 < T
  a : ℝ × ℝ → ℝ
  ma : Measurable a
  κ : ℝ
  hk : 0 < κ
  γ : ℝ
  hg : 0 < γ
  ξ : ℝ → ℝ
  mξ : Measurable ξ
  hξ : ∀ t ∈ Icc 0 T, 0 < ξ t
  ρ : ℝ
  hr : |ρ| < 1

variable (H : Inputs) {t x y z : ℝ}

def v (t : ℝ) := (1-exp (-2*H.κ*t))/(2*H.κ)
def curve (t : ℝ) := H.ξ t * exp (-(H.γ^2) * v H t / 2)

theorem curve_pos (ht : t ∈ Icc 0 H.T) : 0 < curve H t := mul_pos (H.hξ t ht) (exp_pos _)

def data : Data where
  T := H.T
  T_pos := H.pos
  I := univ
  isOpen := isOpen_univ
  interval := ordConnected_univ
  left := -1
  right := 1
  lt := by norm_num
  segment := subset_univ _
  a := H.a
  b w := -H.κ*w.2.2
  eta _ := 1
  V w := curve H w.1 * exp (H.γ*w.2.2)
  rho _ := H.ρ
  ma := H.ma
  mb := by fun_prop
  meta' := measurable_const
  mV := by unfold curve v; have := H.mξ; fun_prop
  mrho := measurable_const
  eta_pos := fun _ _ _ _ _ => one_pos
  V_pos := fun _ ht _ _ _ => mul_pos (curve_pos H ht) (exp_pos _)
  correlation := fun _ _ _ _ _ => H.hr

theorem local_bounds : LocalFactorBounds (data H) :=
  local_of_smooth (b := fun y => -H.κ*y) (e := fun _ => 1) (r := fun _ => H.ρ)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (contDiffOn_const.mul contDiffOn_id) contDiffOn_const contDiffOn_const

theorem scale_eq (ht : t ∈ Icc 0 H.T) (x : ℝ) : (data H).scale.c (t,x) = curve H t := by
  change exp (⨍ y in Icc (-1:ℝ) 1, log (curve H t * exp (H.γ*y))) = _
  have hp := curve_pos H ht
  simp only [log_mul hp.ne' (exp_pos _).ne',log_exp,setAverage_eq,smul_eq_mul]
  rw [integral_add (integrable_const _) ((show Continuous (fun y : ℝ => H.γ*y) by fun_prop
    ).integrableOn_Icc), setIntegral_const,integral_const_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_id,volume_real_Icc,smul_eq_mul]
  norm_num
  convert exp_log hp using 2
  ring

theorem normalized (ht : t ∈ Icc 0 H.T) (x y : ℝ) :
    (data H).normalized (t,x,y) = exp (H.γ*y) := by
  change curve H t * exp (H.γ*y) / (data H).scale.c (t,x) = _
  rw [scale_eq H ht,mul_div_cancel_left₀ _ (curve_pos H ht).ne']

theorem ratio (ht : t ∈ Icc 0 H.T) (x y z : ℝ) :
    (data H).ratio (t,x,y) z = exp (H.γ*y-H.γ*z) := by
  rw [← Data.normalized_ratio,normalized H ht]
  exact (congrArg (fun r => exp (H.γ*y) / r) (normalized H ht x z)).trans (exp_sub ..).symm

/-- The extra time integrability for the unleveraged model is pathwise sharp. -/
theorem unleveraged (Y : ℝ → ℝ) (hy : ContinuousOn Y (Icc 0 H.T)) (X : ℝ → ℝ) :
    IntegrableOn (fun t => (data H).V (t,X t,Y t)) (Icc 0 H.T) ↔
      IntegrableOn H.ξ (Icc 0 H.T) := by
  let f (t : ℝ) := exp (-(H.γ^2) * v H t / 2) * exp (H.γ*Y t)
  have hc : ContinuousOn f (Icc 0 H.T) := by unfold f v; fun_prop
  have hp (t : ℝ) : f t ≠ 0 := by unfold f; positivity
  have he : (fun t => (data H).V (t,X t,Y t)) = fun t => H.ξ t*f t :=
    funext fun _ => mul_assoc ..
  rw [he]
  refine ⟨fun h => ?_,fun h => h.mul_continuousOn hc isCompact_Icc⟩
  have hi := h.mul_continuousOn (hc.inv₀ (fun t _ => hp t)) isCompact_Icc
  simpa only [Pi.inv_apply,mul_assoc,mul_inv_cancel₀ (hp _),mul_one] using hi

end Bergomi
end
end LSV.Calibration.V5
