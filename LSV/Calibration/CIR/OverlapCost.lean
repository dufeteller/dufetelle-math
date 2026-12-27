/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SpatialGap

/-!
# Estimate for the cost of translating the product of price and conditional densities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Slice
variable (S R : Slice)

def outside := (Ioi (0:ℝ)).indicator S.u

theorem outside_integrable : Integrable S.outside volume :=
  (integrable_indicator_iff measurableSet_Ioi).mpr S.integrable

theorem outside_mass : (∫ y, S.outside y) = 1 := by
  rw [outside,integral_indicator measurableSet_Ioi]
  exact S.probability

theorem outside_nonneg (y : ℝ) : 0 ≤ S.outside y :=
  indicator_nonneg (fun _ hy => (S.u_pos hy).le) _

theorem outside_distance : (∫ y, |S.outside y - R.outside y|) = S.distance R := by
  rw [distance,ray,← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases h : y ∈ Ioi (0:ℝ) <;> simp [outside,h])

theorem common_cost {p q c : ℝ} (hc : 0 ≤ c) (hp : c ≤ p) (hq : c ≤ q) :
    (∫ y, |q*R.outside y-p*S.outside y|) ≤ q+p-2*c+c*S.distance R := by
  have hs := S.outside_integrable
  have hr := R.outside_integrable
  have hi := ((hr.const_mul (q-c)).fun_add (hs.const_mul (p-c))).fun_add
    ((hs.sub hr).abs.const_mul c)
  refine (integral_mono ((hr.const_mul q).sub (hs.const_mul p)).abs hi (fun y => ?_)).trans_eq ?_
  · change |q*R.outside y-p*S.outside y| ≤
      (q-c)*R.outside y + (p-c)*S.outside y + c*|S.outside y-R.outside y|
    have h₁ := mul_nonneg (sub_nonneg.mpr hq) (R.outside_nonneg y)
    have h₂ := mul_nonneg (sub_nonneg.mpr hp) (S.outside_nonneg y)
    apply abs_sub_le_iff.mpr
    constructor
    · nlinarith only [h₂,mul_le_mul_of_nonneg_left (neg_le_abs (S.outside y-R.outside y)) hc]
    · nlinarith only [h₁,mul_le_mul_of_nonneg_left (le_abs_self (S.outside y-R.outside y)) hc]
  rw [integral_add ((hr.const_mul _).fun_add (hs.const_mul _)) ((hs.sub hr).abs.const_mul _),
    integral_add (hr.const_mul _) (hs.const_mul _)]
  simp only [integral_const_mul,S.outside_mass,R.outside_mass,S.outside_distance R,Pi.sub_apply]
  ring

end Slice


end
end LSV.Calibration.CIR
