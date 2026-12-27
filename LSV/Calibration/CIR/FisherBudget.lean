/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherParts

/-!
# Global time score bound from the errors of the smoothed equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

variable {p X XX V Y : Field}


def cost (κ : ℝ) (p H : Field) (z : ℝ × ℝ) :=
  p z + (1+(κ/2+2/κ))*z.1^2*H z

def scaled (p R : Field) (ε : ℝ) (z : ℝ × ℝ) := z.1*R z/√(p z+ε)

/-- All constants on the right may be uniform as both regularizations vanish. -/
theorem Regular.budget (h : Regular T p X XX V Y) (hk : 0 < κ) (he : 0 < ε)
    {R H : Field} (hr : Measurable R) (hi : Integrable (cost κ p H) (plane T))
    (ha : ∀ᵐ z ∂plane T, Estimates κ (p z) (X z) (XX z) (V z) (R z) (H z)) :
    MemLp (scaled p R ε) 2 (plane T) ∧
    (∫ z, scaled p R ε z^2 ∂plane T) ≤ (∫ z, cost κ p H z ∂plane T)/(κ^3/4) := by
  obtain ⟨hw,h₀⟩ := h.work_nonneg he
  have hm : Measurable (scaled p R ε) :=
    (measurable_fst.mul hr).div (h.density.meas.add_const _).sqrt
  have hh : ∀ᵐ z ∂plane T, scaled p R ε z^2 ≤
      (cost κ p H z - work p X XX V ε z)/(κ^3/4) := by
    filter_upwards [ha] with z hz
    rw [le_div_iff₀' (by positivity),le_sub_iff_add_le,scaled,div_pow,
      sq_sqrt (add_nonneg hz.positive he.le),mul_pow]
    exact hz.bound hk he _
  have hj := (hi.sub hw).div_const (κ^3/4)
  have hs : Integrable (fun z => scaled p R ε z^2) (plane T) :=
    hj.mono' (hm.pow_const 2).aestronglyMeasurable (hh.mono fun _ hz =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le hz)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs,
    (integral_mono_ae hs hj hh).trans ?_⟩
  simp only [Pi.sub_apply,integral_div,integral_sub hi hw]
  exact div_le_div_of_nonneg_right (sub_le_self _ h₀) (by positivity)

end Fisher

end
end LSV.Calibration.CIR
