/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveTime

/-!
# Integration across the accumulation date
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


theorem seed_cont : Continuous F.seed :=
  (((F.length_cont.comp continuous_fst).pow 2).mul F.cos_cont).mul
    (smooth.continuous.comp continuous_snd)

theorem primitive (t x : ℝ) : (∫ v in (0:ℝ)..t, F.velocity (v,x)) = F.seed (t,x) := by
  let V (t : ℝ) := F.velocity (t,x)
  have hc : Continuous V := F.velocity_cont.comp (continuous_id.prodMk continuous_const)
  have he (v : ℝ) (hv : v ≤ 1/2) : (∫ t in (0:ℝ)..v, V t) = 0 := by
    have hh : EqOn V (fun _ => 0) (uIcc 0 v) :=
      fun t ht => (F.early (ht.2.trans (max_le (by norm_num) hv)) x).2.2
    rw [intervalIntegral.integral_congr hh,intervalIntegral.integral_zero]
  rcases le_or_gt t (1/2) with ht|ht
  · exact (he _ ht).trans (F.early ht x).1.symm
  have hh : Continuous (fun t => F.seed (t,x)) :=
    F.seed_cont.comp (continuous_id.prodMk continuous_const)
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hh.continuousOn
    (fun v hv => F.time_seed hv.1 x) (hc.intervalIntegrable (1/2) t)
  change (∫ t in (0:ℝ)..t, V t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable _ t),he _ le_rfl,zero_add,hv,(F.early le_rfl x).1,sub_zero]

end Frequency

end Wave
end
end LSV.Calibration.CIR
