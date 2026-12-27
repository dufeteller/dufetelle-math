/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveObstruction
import LSV.Calibration.CIR.LayerEnergy

/-!
# A common spatial scale for the conditional layers and the price probes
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

variable {ν K : ℝ}


def width (r : ℝ) := r^F.m

theorem width_small (hr : Fine r) : F.width r ∈ Ioc (0:ℝ) (1/2) := by
  refine ⟨pow_pos hr.1 _,?_⟩
  have hh := pow_le_pow_of_le_one hr.1.le (show r ≤ 1 by linarith [hr.2]) F.m_pos
  rw [pow_one] at hh
  exact hh.trans (by linarith [hr.2])

theorem comparable (hr : Fine r) (ht : t ∈ slab r) :
    F.width r ≤ F.length t ∧ F.length t ≤ 3^F.m * F.width r := by
  obtain ⟨hh,hu,hv,_⟩ := slab_clock hr ht
  refine ⟨pow_le_pow_left₀ hr.1.le (by rw [clock_eq hh]; linarith [ht.1]) _,?_⟩
  rw [width,← mul_pow]
  exact pow_le_pow_left₀ hu.le hv _

theorem probe_x (hr : 0 < r) (t x : ℝ) :
    HasDerivAt (fun z => F.probe r (t,z)) (grad (F.probe r) (t,x)) x :=
  ((F.probe_smooth hr).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

theorem grad_eq (hr : 0 < r) (t x : ℝ) :
    grad (F.probe r) (t,x) = window r t * deriv cut x * sin (F.phase t x) +
      window r t * cut x * cos (F.phase t x) / F.length t := by
  have hh := (((cut_smooth.differentiable (by simp) x).hasDerivAt.const_mul
    (window r t)).mul (F.phase_x t x).sin)
  rw [(F.probe_x hr t x).unique hh]
  ring

theorem grad_cont (hr : 0 < r) : Continuous (grad (F.probe r)) :=
  ((F.probe_smooth hr).continuous_fderiv (by simp)).clm_apply continuous_const

theorem grad_zero (hr : 0 < r) (hz : (t,x) ∉ slab r ×ˢ prices) :
    grad (F.probe r) (t,x) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := grad (F.probe r)) fun h =>
    hz (F.probe_support hr (tsupport_fderiv_apply_subset ℝ _ h))

theorem grad_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (hr : Fine r) (t x : ℝ) :
    |grad (F.probe r) (t,x)| ≤ (K+1)/F.width r := by
  have hd := (F.width_small hr).1
  by_cases ht : t ∈ slab r
  · have hh := (F.comparable hr ht).1
    have hu := hd.trans_le hh
    have hw : |window r t| ≤ 1 := (abs_of_nonneg (cut_range _).1).le.trans (cut_range _).2
    have hx : |cut x| ≤ 1 := (abs_of_nonneg (cut_range _).1).le.trans (cut_range _).2
    rw [F.grad_eq hr.1]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_div,abs_of_pos hu]
    calc
      _ ≤ 1*K*1+1*1*1/F.width r := by
        gcongr
        · exact hK _
        · exact abs_sin_le_one _
        · exact abs_cos_le_one _
      _ ≤ _ := by
        simp only [one_mul,mul_one,add_div]
        exact add_le_add (le_div_self hk hd (by linarith [(F.width_small hr).2])) le_rfl
  rw [F.grad_zero hr.1 (fun h => ht h.1),abs_zero]
  positivity

def signal (ν r : ℝ) (z : Pt) := Layer.size ν (F.width r) * F.probe r z

theorem signal_deriv (hr : Fine r) (ν t x : ℝ) :
    HasDerivAt (fun z => F.signal ν r (t,z))
      (Layer.size ν (F.width r) * grad (F.probe r) (t,x)) x :=
  (F.probe_x hr.1 t x).const_mul _

theorem signal_bound (hr : Fine r) (ν : ℝ) (z : Pt) :
    |F.signal ν r z| ≤ Layer.size ν (F.width r) := by
  have hs := Layer.size_pos (F.width_small hr) ν
  rw [signal,abs_mul,abs_of_pos hs]
  exact mul_le_of_le_one_right hs.le ((F.is_probe hr).bound _)

theorem signal_rate (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (hr : Fine r)
    (ν t x : ℝ) : |Layer.size ν (F.width r) * grad (F.probe r) (t,x)| ≤
      (K+1)*Layer.size ν (F.width r)/F.width r := by
  have hs := Layer.size_pos (F.width_small hr) ν
  rw [abs_mul,abs_of_pos hs,mul_comm (K+1),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (F.grad_bound hk hK hr t x) hs.le

end Frequency

end Wave
end
end LSV.Calibration.CIR
