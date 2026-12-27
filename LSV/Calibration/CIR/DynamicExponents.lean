/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxScale
import LSV.Calibration.CIR.Quotient

/-!
# Exponents for the two-variable dynamic summation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}


/-- The factor on the flux is B^w. The basic case uses w = 1, the
bounded conditional dispersion case uses w = 1/2. The interpolation
exponent b stands for (1/2 - 1/P)(1 - λ₀). -/
structure Tuning (p w ξ : ℝ) where
  P : ℝ
  b : ℝ
  η : ℝ
  large : 2 < P
  positive : 0 < b
  room : b < 1/2-1/P
  small : η ∈ Ioo (0:ℝ) (1/2)
  frequency : 3*η ≤ ξ*(1/2-1/P-b)
  moment : w+3*η ≤ p*b
  threshold : 1/2 ≤ w

theorem tuning (hw : 1/2 ≤ w) (hp : 2*w < p) (hξ : 0 < ξ) :
    Nonempty (Tuning p w ξ) := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨b,hb,hb'⟩ := exists_between (show w/p < 1/2 from
    (div_lt_iff₀ hp₀).mpr (by linarith))
  have hb₀ : 0 < b := (div_pos (by linarith : 0 < w) hp₀).trans hb
  have hb₁ : w < p*b := by linarith [(div_lt_iff₀ hp₀).mp hb]
  let P := 2/(1/2-b)
  have he : 0 < 1/2-b := by linarith
  have hP : 2 < P := (lt_div_iff₀ he).mpr (by linarith)
  have hr : b < 1/2-1/P := by
    unfold P
    rw [div_div_eq_mul_div]
    linarith
  let η := min (1/4) (min (ξ*(1/2-1/P-b)/3) ((p*b-w)/3))
  have hη : 0 < η := lt_min (by norm_num) (lt_min
    (div_pos (mul_pos hξ (sub_pos.mpr hr)) (by norm_num))
    (div_pos (sub_pos.mpr hb₁) (by norm_num)))
  have ht : η ≤ 1/4 := min_le_left _ _
  have hh : η ≤ min (ξ*(1/2-1/P-b)/3) ((p*b-w)/3) := min_le_right _ _
  exact ⟨⟨P,b,η,hP,hb₀,hr,⟨hη,by linarith⟩,by linarith [(le_min_iff.mp hh).1],
    by linarith [(le_min_iff.mp hh).2],hw⟩⟩

namespace Tuning
variable (S : Tuning p w ξ)

def gain := ξ*(1/2-1/S.P-S.b)
def power := 1/2+S.b
def order := 1/2+S.η

theorem gain_pos : 0 < S.gain := lt_of_lt_of_le (by linarith [S.small.1]) S.frequency

theorem power_range : S.power ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < 1/S.P := by have := S.large; exact div_pos one_pos (by linarith)
  unfold power
  constructor <;> linarith [S.positive,S.room]

theorem order_range : S.order ∈ Ioo (1/2:ℝ) 1 := by
  unfold order
  constructor <;> linarith [S.small.1,S.small.2]

theorem resolution_cost : S.order*(1+S.η) ≤ 1/2+2*S.η := by
  unfold order
  nlinarith [S.small.1,S.small.2]

theorem first_gain : S.η ≤ S.gain + 1/2-S.order*(1+S.η) := by
  have he : 3*S.η ≤ S.gain := S.frequency
  linarith [S.resolution_cost]

theorem first_moment : S.order*(1+S.η)-p*S.b ≤ -S.η := by
  linarith [S.resolution_cost,S.threshold,S.moment]

theorem second_moment : w-p*S.b ≤ -S.η := by linarith [S.small.1,S.moment]

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
