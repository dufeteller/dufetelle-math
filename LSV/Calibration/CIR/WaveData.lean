/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveFields

/-!
# Continuity at the accumulation date and choice of perturbation size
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


theorem length_cont : Continuous F.length := clock_cont.pow _
theorem speed_cont : Continuous F.speed := clock_cont.pow _
theorem cos_cont : Continuous (F.wave cos) := F.wave_cont continuous_cos abs_cos_le_one
theorem sin_cont : Continuous (F.wave sin) := F.wave_cont continuous_sin abs_sin_le_one

theorem mass_cont : Continuous F.mass := by
  have hh := F.length_cont
  have hc := F.cos_cont
  have hs := F.sin_cont
  have h := smooth.continuous
  have h₁ := smooth₁.continuous
  have h₂ := smooth₂.continuous
  have hl := hh.comp (continuous_fst (Y := ℝ))
  have hb := h.comp (continuous_snd (X := ℝ))
  have hd := h₁.comp (continuous_snd (X := ℝ))
  exact (hc.mul ((hl.mul (hl.mul ((h₂.comp continuous_snd).add hd))).sub hb)).sub
    (hs.mul (hl.mul ((continuous_const.mul hd).add hb)))

theorem velocity_cont : Continuous F.velocity := by
  have hh := F.length_cont
  have hc := F.cos_cont
  have hs := F.sin_cont
  have hv := F.speed_cont
  have h := smooth.continuous
  have hb := h.comp (continuous_snd (X := ℝ))
  have hm := hv.comp (continuous_fst (Y := ℝ))
  exact (hc.mul (((continuous_const.mul (hh.comp continuous_fst)).mul hm).mul hb)).add
    (hs.mul ((continuous_const.mul hb).add
      ((continuous_const.mul hm).mul (continuous_snd.mul hb))))

theorem early (ht : t ≤ 1/2) (x : ℝ) :
    F.seed (t,x) = 0 ∧ F.mass (t,x) = 0 ∧ F.velocity (t,x) = 0 := by
  simp [seed,mass,velocity,wave,height,F.length_zero ht]

theorem admissible (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s) :
    ∃ a, Admissible F.mass F.velocity s a :=
  perturb hs (F.regular_mass hs hd) (F.regular_velocity hs hd)
    F.mass_inside F.velocity_inside F.mass_cont.measurable F.velocity_cont.measurable

theorem speed_mul (t : ℝ) : F.speed t * clock t = F.length t := by
  rw [speed,← pow_succ,Nat.sub_add_cancel F.m_pos]
  rfl

end Frequency

end Wave
end
end LSV.Calibration.CIR
