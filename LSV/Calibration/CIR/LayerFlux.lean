/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerBackground

/-!
# The leading oscillation in the actual spatial flux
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

variable {ν K B : ℝ}

namespace Frequency
variable (F : Frequency)


def oscError (z : Pt) :=
  (F.lead z.1 z.2 - 2*(F.m:ℝ)*F.speed z.1)*sin (F.phase z.1 z.2) +
    F.length z.1 * (3*(F.m:ℝ)*F.speed z.1) * cos (F.phase z.1 z.2)

def oscillation (z : Pt) := F.lead z.1 z.2 * cos (F.phase z.1 z.2) +
    F.length z.1 * F.oscError z

theorem osc_cont (hr : Fine r) : ContinuousOn F.oscillation (slab r ×ˢ prices) := by
  have hc : ContinuousOn (fun z : Pt => F.phase z.1 z.2) (slab r ×ˢ prices) := by
    have hl : Continuous (fun z : Pt => F.length z.1) := F.length_cont.comp continuous_fst
    have hp : ∀ z ∈ slab r ×ˢ prices, F.length z.1 ≠ 0 :=
      fun z hz => (F.length_pos (slab_clock hr hz.1).1).ne'
    exact (continuousOn_snd.div hl.continuousOn hp).add
      ((clock_cont.comp continuous_fst).continuousOn.div (hl.pow 2).continuousOn
        (fun z hz => pow_ne_zero 2 (hp z hz)))
  have hs := F.speed_cont
  have hl := F.length_cont
  unfold oscillation oscError lead
  fun_prop

theorem velocity_core (hb : F.b = 0) (t : ℝ) (hx : |x| < 1) :
    F.velocity (t,x) = F.length t * cos (F.phase t x) * (3*(F.m:ℝ)*F.length t*F.speed t)
      + F.length t * sin (F.phase t x) * F.lead t x := by
  simp only [velocity,wave,height,hb,(plateau hx).1,lead,Nat.cast_zero,pow_zero]
  ring

theorem velocity_dx (hb : F.b = 0) (ht : 1/2 < t) (hx : |x| < 1) :
    HasDerivAt (fun z => F.velocity (t,z))
      (F.oscillation (t,x) - F.velocity (t,x)) x := by
  have hi : HasDerivAt (F.lead t) (F.m*F.speed t) x := by
    unfold lead; simpa using (((hasDerivAt_id' x).const_mul ((F.m:ℝ)*F.speed t)).const_add (2*(F.m:ℝ)-1))
  have hh := (((F.phase_x t x).cos.const_mul (F.length t)).mul_const
    (3*(F.m:ℝ)*F.length t*F.speed t)).add (((F.phase_x t x).sin.const_mul (F.length t)).mul hi)
  have he := continuous_abs.continuousAt.eventually (gt_mem_nhds hx)
  have hd := hh.congr_of_eventuallyEq
    (show (fun z => F.velocity (t,z)) =ᶠ[𝓝 x] _ from he.mono fun _ hz => F.velocity_core hb t hz)
  convert hd using 1
  rw [F.velocity_core hb t hx,oscillation,oscError]
  have := F.length_pos ht
  field_simp
  ring

theorem flux_eq (ha : Admissible F.mass F.velocity 0 a) (hb : F.b = 0)
    (hr : Fine r) (ht : t ∈ slab r) (hx : |x| < 1) :
    flux (coefficient F.mass F.velocity a) (density F.mass a) (t,x) =
      background (t,x) + 2*a*F.oscillation (t,x) := by
  have hu : t ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [(slab_time hr ht).1],by linarith [(slab_time hr ht).2]⟩
  have hd := (x_grad (z := (t,x)) (base_smooth hu.1)).add
    ((F.velocity_dx hb (slab_clock hr ht).1 hx).const_mul (2*a))
  have he : deriv (fun z => base (t,z) + 2*a*F.velocity (t,z)) x =
      grad base (t,x) + 2*a*(F.oscillation (t,x)-F.velocity (t,x)) := hd.deriv
  simp only [flux,ha.identity _ hu,he,background]
  ring

end Frequency

end Wave
end
end LSV.Calibration.CIR
