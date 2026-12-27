/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogDirections

/-!
# Moving the time derivative of the price density to the flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {G : ℝ × ℝ → ℝ}


theorem price_parts (hn : N ≠ 0) (hr : 0 < r)
    (hf : Continuous f) (hg : Continuous g) (hd : ∀ y, HasDerivAt g (f y) y) (x : ℝ) :
    mix N r f x = ∫ y, deriv (kernel N r) (x-y)*g y := by
  let k := kernel N r
  have hc := kernel_smooth N r
  have hk : HasCompactSupport k := HasCompactSupport.intro isCompact_Icc
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (support hn hr h)))
  have ht := (contDiff_infty_iff_deriv.mp hc).2.continuous
  have hv : Continuous (fun y => g (x-y)) := hg.comp (continuous_const.sub continuous_id)
  have hu : Continuous (fun y => -f (x-y)) := (hf.comp (continuous_const.sub continuous_id)).neg
  have hh (y : ℝ) : HasDerivAt (fun z => g (x-z)) (-f (x-y)) y := by
    simpa only [Function.comp_def,mul_neg,mul_one] using!
      (hd (x-y)).comp y ((hasDerivAt_id' y).const_sub x)
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => (hc.differentiable (by simp) y).hasDerivAt) (fun y _ => hh y)
    ((hc.continuous.mul hu).integrable_of_hasCompactSupport hk.mul_right)
    ((ht.mul hv).integrable_of_hasCompactSupport hk.deriv.mul_right)
    ((hc.continuous.mul hv).integrable_of_hasCompactSupport hk.mul_right)
  simp_rw [mul_neg,integral_neg,neg_inj] at he
  rw [mix_shift,he,← integral_sub_left_eq_self (fun y => deriv (kernel N r) y*g (x-y)) volume x]
  simp only [sub_sub_cancel]

/-- A smooth positive target density, a continuous flux G with Q_t = G_x,
and a common pointwise majorant of both high moments. -/
structure Flow (I : Set ℝ) (N : ℕ) (Q G E : ℝ × ℝ → ℝ)  : Prop extends Model I Q E where
  smooth : ContDiffOn ℝ ∞ Q (slab I)
  flux : ContinuousOn G (slab I)
  equation : ∀ z ∈ slab I, HasDerivAt (row G z.1) (time Q z) z.2
  score_cost : ∀ z ∈ slab I, Q z*(|price Q z|/Q z)^N ≤ E z
  flux_cost : ∀ z ∈ slab I, Q z*(|G z|/Q z)^N ≤ E z

namespace Flow
variable (A : Flow I N Q G E)
include A

theorem point (hz : z ∈ slab I) : ContDiffAt ℝ ∞ Q z :=
  A.smooth.contDiffAt ((A.interior.preimage continuous_fst).mem_nhds hz)

theorem score_line (hz : z ∈ slab I) : Continuous (row (price Q) z.1) :=
  slice_cont (I := I) ((A.smooth.continuousOn_fderiv_of_isOpen
    (A.interior.preimage continuous_fst) (by simp)).clm_apply continuousOn_const) hz

theorem log_derivatives (hn : N ≠ 0) (hr : 0 < r) (hz : z ∈ slab I) :
    time (approx N Q r) z =
      (∫ y, deriv (kernel N r) (z.2-y)*G (z.1,y))/smoothMass N Q r z ∧
    price (approx N Q r) z =
      mix N r (row (price Q) z.1) z.2/smoothMass N Q r z := by
  have he := A.regular hn hr A.smooth hz
  have ho : IsOpen (slab I) := A.interior.preimage continuous_fst
  have hc := (mass_smooth hn hr A.interior A.smooth).contDiffAt (ho.mem_nhds hz)
  have hp : 0 < smoothMass N Q r z :=
    mix_pos hn hr (A.continuous (t := z.1) hz).1 (fun x => A.pos (z.1,x) hz) z.2
  have hm := mass_pos hn hr
  have hh := (div_pos hp hm).ne'
  obtain ⟨h1,h2⟩ := smooth_directions hn hr A.interior A.smooth hz
  have hu : ContinuousOn (time Q) (slab I) :=
    (A.smooth.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  rw [price_parts hn hr (slice_cont (t := z.1) hu hz) (slice_cont (t := z.1) A.flux hz)
    (fun y => A.equation (z.1,y) hz)] at h1
  constructor
  · have hs := ((ht hc).div_const (mass N r)).log hh
    exact (ht he).unique hs |>.trans (by rw [h1]; field_simp; rfl)
  have hs := ((hx hc).div_const (mass N r)).log hh
  exact (hx he).unique hs |>.trans (by rw [h2]; field_simp)

end Flow

end LogApprox
end
end LSV.Calibration.CIR
