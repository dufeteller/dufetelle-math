/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveAction

/-!
# A smooth time window contracting to an interior date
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

variable {φ : Field}


def cut (x : ℝ) := small (2*x)
theorem cut_smooth : ContDiff ℝ ∞ cut := small.contDiff.comp (contDiff_const.mul contDiff_id)
theorem cut_range (x : ℝ) : cut x ∈ Icc (0:ℝ) 1 := ⟨small.nonneg,small.le_one⟩
theorem cut_one (hx : |x| ≤ 1/2) : cut x = 1 :=
  small_one (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
theorem cut_support : tsupport cut ⊆ prices := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  have hh := abs_le.mpr (small_support (subset_tsupport _ (show small (2*x) ≠ 0 from hx)))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  exact abs_le.mp (by linarith)

theorem cut_bound : ∃ C ≥ 0, ∀ x, |deriv cut x| ≤ C := by
  have hh := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport cut).trans cut_support)
  obtain ⟨C,h⟩ := hh.deriv.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp cut_smooth).2.continuous
  exact ⟨C,(norm_nonneg _).trans (h 0),h⟩

def slab (r : ℝ) := Icc (1/2+r) (1/2+3*r)
def centre (r : ℝ) := Icc (1/2+3*r/2) (1/2+5*r/2)
def position (r t : ℝ) := (t-1/2-2*r)/r
def window (r t : ℝ) := cut (position r t)
def Fine (r : ℝ) := r ∈ Ioc (0:ℝ) (1/16)

theorem window_smooth (r : ℝ) : ContDiff ℝ ∞ (window r) :=
  cut_smooth.comp (show ContDiff ℝ ∞ (position r) by unfold position; fun_prop)

theorem window_one (hr : 0 < r) (ht : t ∈ centre r) : window r t = 1 := by
  apply cut_one
  rw [position,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem window_support (hr : 0 < r) : tsupport (window r) ⊆ slab r := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  have hh := cut_support (subset_tsupport _ (show cut (position r t) ≠ 0 from ht))
  have hl := (le_div_iff₀ hr).mp hh.1
  have hu := (div_le_iff₀ hr).mp hh.2
  exact ⟨by linarith,by linarith⟩

theorem slab_time (hr : Fine r) : slab r ⊆ times :=
  Icc_subset_Icc (by linarith [hr.1]) (by linarith [hr.2])

theorem slab_clock (hr : Fine r) (ht : t ∈ slab r) :
    1/2 < t ∧ 0 < clock t ∧ clock t ≤ 3*r ∧ clock t ≤ 1/4 := by
  have h : 1/2 < t := by linarith [hr.1,ht.1]
  rw [clock_eq h]
  exact ⟨h,by linarith,by linarith [ht.2],by linarith [ht.2,hr.2]⟩

end Wave
end
end LSV.Calibration.CIR
