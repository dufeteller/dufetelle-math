/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveProbe

/-!
# The singular leading term and the bounded spatial correction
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


theorem plateau (hx : |x| < 1) : bump x = 1 ∧ bump₁ x = 0 ∧ bump₂ x = 0 := by
  have he : bump =ᶠ[𝓝 x] fun _ => 1 :=
    ((continuous_abs.continuousAt.eventually (gt_mem_nhds hx))).mono fun _ h => small_one h.le
  have hd : bump₁ =ᶠ[𝓝 x] fun _ => 0 :=
    (he.deriv).trans (Eventually.of_forall fun _ => deriv_const _ _)
  exact ⟨he.eq_of_nhds,hd.eq_of_nhds,hd.deriv_eq.trans (deriv_const _ _)⟩

theorem mass_core (t : ℝ) (hx : |x| < 1) :
    F.mass (t,x) = -(F.height t)*(cos (F.phase t x)+F.length t*sin (F.phase t x)) := by
  obtain ⟨h,h₁,h₂⟩ := plateau hx
  simp only [mass,h,h₁,h₂,wave]
  ring

theorem leading (hr : Fine r) (ht : t ∈ slab r) (hx : |x| ≤ 1) :
    1 ≤ F.lead t x ∧ F.lead t x ≤ 3*(F.m:ℝ) := by
  obtain ⟨_,hu,_,hu'⟩ := slab_clock hr ht
  have hu₁ : F.speed t ≤ 1 := pow_le_one₀ hu.le (by linarith)
  have he : |F.speed t*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ F.speed t by unfold speed; positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu₁).trans hx
  have hm : (2:ℝ) ≤ F.m := by exact_mod_cast F.two
  have hh := abs_le.mp he
  unfold lead
  constructor <;> nlinarith [hh.1,hh.2]

theorem scale_lower (hr : Fine r) (ht : t ∈ slab r) :
    1/(9*r^2) ≤ F.height t/F.length t^2 := by
  obtain ⟨ht₀,hu,hu',hv⟩ := slab_clock hr ht
  have hl := F.length_pos ht₀
  have hz := hr.1
  have he : F.length t ≤ clock t^F.b * (9*r^2) := by
    have hh := pow_le_pow_of_le_one hu.le (show clock t ≤ 1 by linarith) F.gap
    rw [pow_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  rw [height]
  field_simp
  rwa [mul_comm (9*r^2)]

theorem product_eq (hr : Fine r) (ht : t ∈ slab r) (hx : |x| < 1) :
    F.mass (t,x)*dt (F.probe r) (t,x) =
       F.height t / F.length t^2 * F.lead t x * window r t * cut x * cos (F.phase t x)^2 +
       clock t^F.b * F.lead t x * window r t * cut x * sin (F.phase t x) * cos (F.phase t x) +
       F.mass (t,x)*cut x*(deriv cut (position r t)/r)*sin (F.phase t x) := by
  have hu := (slab_clock hr ht).1
  have hp := F.length_pos hu
  rw [F.mass_core _ hx,F.probe_dt hr.1 hu,height]
  field_simp
  ring

end Frequency

end Wave
end
end LSV.Calibration.CIR
