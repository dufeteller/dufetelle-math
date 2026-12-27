/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveData

/-!
# The oscillatory potential is the time integral of the perturbed flux potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)


theorem clock_deriv (ht : 1/2 < t) : HasDerivAt clock 1 t :=
  ((hasDerivAt_id' t).sub_const (1/2)).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun _ hz => clock_eq hz)

theorem time_length (ht : 1/2 < t) :
    HasDerivAt F.length (F.m*F.speed t) t := by
  simpa only [mul_one,speed,length] using! (clock_deriv ht).pow F.m

theorem time_phase (ht : 1/2 < t) (x : ℝ) :
    HasDerivAt (fun v => F.phase v x)
      ((1-2*(F.m:ℝ)-F.m*F.speed t*x)/(F.length t)^2) t := by
  have hp := F.length_pos ht
  have h := F.time_length ht
  have he := (((hasDerivAt_const t x).div h hp.ne').add
    ((clock_deriv ht).div (h.pow 2) (pow_ne_zero 2 hp.ne')))
  convert he using 1 <;> try rfl
  simp only [Pi.pow_apply]
  norm_num
  have hh := F.speed_mul t
  field_simp
  linear_combination 2*(F.m:ℝ) * hh

theorem time_amplitude (ht : 1/2 < t) :
    HasDerivAt (fun v => (F.length v)^2 * F.height v)
      (F.height t*((3*(F.m:ℝ)+F.b)*F.length t*F.speed t)) t := by
  have he := (F.time_length ht).pow 2 |>.mul ((F.time_length ht).mul ((clock_deriv ht).pow F.b))
  convert he using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.mul_apply]
  unfold height
  have hh := F.speed_mul t
  by_cases hb : F.b = 0
  · rw [hb]
    norm_num
    ring
  have hp := Nat.pos_of_ne_zero hb
  have hu : 0 < clock t := by rw [clock_eq ht]; linarith
  rw [show clock t^(F.b-1) = clock t^F.b/clock t by
    rw [eq_div_iff hu.ne',← pow_succ,Nat.sub_add_cancel hp]]
  norm_num
  field_simp
  linear_combination (F.length t)^2 * (F.b:ℝ) * hh

theorem time_seed (ht : 1/2 < t) (x : ℝ) :
    HasDerivAt (fun v => F.seed (v,x)) (F.velocity (t,x)) t := by
  have hd := ((F.time_amplitude ht).mul (F.time_phase ht x).cos).mul_const (bump x)
  have he : (fun v => F.seed (v,x)) =
      fun v => F.length v^2*F.height v*cos (F.phase v x)*bump x := by
    funext v
    unfold seed wave
    ring
  rw [he]
  convert hd using 1
  have hp := F.length_pos ht
  unfold velocity wave
  field_simp
  ring

end Frequency

end Wave
end
end LSV.Calibration.CIR
