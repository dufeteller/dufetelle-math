/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Barrier
import LSV.Calibration.CIR.WeightedGrowth

/-!
# Absolute control of the singular generator for the weighted potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Weighted
variable (P : Parameters) {α b : ℝ} (hα : 0 < α) (ha : α < min P.ν 1) (hb : 2 ≤ b)

include hα ha hb in
theorem absolute :
    ∃ C : ℝ, ∀ y > 0, |P.generator y (first α b y) (second α b y)| ≤ C * (1+R α b y) := by
  obtain ⟨D,c,hc,h⟩ := lyapunov P hα ha hb
  have he := edge_pos P ha
  have hk := P.hk
  have ht := P.ht
  have hp : 0 < b := by linarith
  refine ⟨|D| + b*P.κ*2^b + edge P α,fun y hy => ?_⟩
  have hR : 0 ≤ R α b y := by unfold R; positivity
  have hD : D ≤ |D| *(1+R α b y) := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have hE : edge P α*y^(-α) ≤ edge P α*(1+R α b y) :=
    mul_le_mul_of_nonneg_left (by unfold R; linarith [rpow_pos_of_pos hy b]) he.le
  have hB : y*(1+y)^(b-1) ≤ 2^b*(1+R α b y) := by
    calc
      _ ≤ (1+y)*(1+y)^(b-1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1+y)^b := by rw [rpow_sub_one (by positivity : 1+y ≠ 0),mul_div_cancel₀ _ (by positivity)]
      _ ≤ 2^b*(1+y^b) := one_add_rpow_le _ _ hy.le hp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold R; linarith [rpow_pos_of_pos hy (-α)]) (by positivity)
  have hlo : -(b*P.κ*2^b + edge P α)*(1+R α b y) ≤
      P.generator y (first α b y) (second α b y) := by
    have hu := mul_le_mul_of_nonneg_left hB (mul_pos hp hk).le
    have h₁ : 0 ≤ P.κ*P.θ*b*(1+y)^(b-1) := by positivity
    have h₂ : 0 ≤ P.σ^2*y/2*(b*(b-1)*(1+y)^(b-1-1)) := by
      have : 0 ≤ b-1 := by linarith
      positivity
    have h₃ : 0 ≤ (1-α)*P.κ*y^(1-α) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (lt_min_iff.mp ha).2.le) hk.le) (by positivity)
    rw [split P α b hy,Parameters.generator,Parameters.drift]
    linarith only [hu,hE,h₁,h₂,h₃]
  have h₄ : 0 ≤ |D| *(1+R α b y) := by positivity
  have h₅ : 0 ≤ (b*P.κ*2^b + edge P α)*(1+R α b y) := by positivity
  exact abs_le.mpr ⟨by linarith only [hlo,h₄],
    by linarith only [h y hy,hD,h₅,mul_nonneg hc.le hR]⟩

def barrier : Barrier P (Potential.weighted hα (lt_min_iff.mp ha).2 hb) where
  slope := first α b
  curvature := second α b
  first := fun _ hy => (derivatives hα (lt_min_iff.mp ha).2 hb hy).1
  second := fun _ hy => (derivatives hα (lt_min_iff.mp ha).2 hb hy).2
  measurable := by unfold Parameters.generator Parameters.drift first second; fun_prop
  growth := by
    obtain ⟨C,h⟩ := absolute P hα ha hb
    exact ⟨α,b,C,(lt_min_iff.mp ha).1,by linarith,h⟩

end Weighted

end
end LSV.Calibration.CIR
