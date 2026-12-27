/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicScale

/-!
# A normalized four-factor inequality for the localized layer pairings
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

namespace Tuning
variable (S : Tuning p w ξ)


def spare := 1/2-1/S.P-S.b

theorem spare_range : S.spare ∈ Ioo (0:ℝ) (1/2) := by
  have he := S.large
  have hh : 0 < 1/S.P := div_pos one_pos (by linarith)
  unfold spare
  constructor <;> linarith [S.positive,S.room]

theorem P_pos : 0 < S.P := by linarith [S.large]

theorem normalized {f g u H : ℝ} (hn : 0 < N) (hr : 0 < r) (hb : 0 < B) (hL : 0 < L)
    (hu : u ∈ Icc (0:ℝ) 1) (hf : f^2/N ≤ H) (hg : (|g|/L)^S.P ≤ H)
    (ha : u^2/r^ξ ≤ H) (he : 1/(N*B^(-p)) ≤ H) :
    |f| *|g| *u ≤ √N * L * S.delta N r B * H := by
  have hp := (show 0 < 1/(N*B^(-p)) by positivity).trans_le he
  have h₁ : |f| ≤ √N * H^((1:ℝ)/2) := by
    have hh := sqrt_le_sqrt ((div_le_iff₀ hn).mp hf)
    rwa [sqrt_sq_eq_abs,sqrt_mul hp.le,mul_comm,sqrt_eq_rpow H] at hh
  have h₂ : |g| ≤ L*H^(1/S.P) := by
    have hs := S.P_pos
    have hh := rpow_le_rpow (by positivity) hg (by positivity : 0 ≤ 1/S.P)
    rw [← rpow_mul (by positivity),mul_one_div_cancel hs.ne',rpow_one,div_le_iff₀ hL,
      mul_comm] at hh
    exact hh
  have h₃ : u ≤ r^S.gain * H^S.spare := by
    have hh := rpow_le_rpow (sq_nonneg u) ((div_le_iff₀ (by positivity)).mp ha)
      S.spare_range.1.le
    rw [mul_rpow hp.le (by positivity),← rpow_mul hr.le,mul_comm (H^_),← rpow_two,
      ← rpow_mul hu.1] at hh
    apply le_trans _ hh
    rcases hu.1.eq_or_lt with h|h
    · rw [← h]
      positivity
    simpa only [rpow_one] using (rpow_le_rpow_of_exponent_ge h hu.2
      (show 2*S.spare ≤ 1 by linarith [S.spare_range.2]))
  have h₄ : 1 ≤ (N*B^(-p))^S.b * H^S.b := by
    have hh := rpow_le_rpow zero_le_one ((div_le_iff₀ (by positivity)).mp he) S.positive.le
    rwa [one_rpow,mul_comm (H),mul_rpow (by positivity) hp.le] at hh
  have hh := mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    h₃ hu.1 (by positivity)) h₄ zero_le_one (by positivity)
  rw [mul_one] at hh
  apply hh.trans
  have hz : H^((1:ℝ)/2)*H^(1/S.P)*H^S.spare*H^S.b = H := by
    rw [← rpow_add hp,← rpow_add hp,← rpow_add hp,
      show 1/2+1/S.P+S.spare+S.b = 1 by unfold spare; ring,rpow_one]
  rw [delta]
  conv => rhs; arg 2; rw [← hz]
  exact le_of_eq (by ring)

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
