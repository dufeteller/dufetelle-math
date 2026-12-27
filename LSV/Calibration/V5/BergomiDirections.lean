/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Bergomi

/-!
# Entropy coefficients after cancellation of the forward variance curve
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Bergomi

variable (H : Inputs) {t x y z l : ℝ}


theorem root (ht : t ∈ Icc 0 H.T) (x y : ℝ) :
    √((data H).normalized (t,x,y)) = exp (H.γ/2*y) := by
  rw [normalized H ht,show exp (H.γ*y) = exp (H.γ/2*y)^2 by
    rw [sq,← exp_add]; congr 1;ring,sqrt_sq (exp_pos _).le]

theorem exponential (a c : ℝ) : SectionDerivative univ (fun y => c*exp (a*y))
    (fun y => c*a*exp (a*y)) := by
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => ?_,ae_of_all _ fun y => ?_⟩
  · exact (show ContDiff ℝ 1 (fun y : ℝ => c*exp (a*y)) by
      fun_prop).contDiffOn.absolutelyContinuousOnInterval
  convert (((hasDerivAt_id' y).const_mul a).exp).const_mul c using 1
  ring

def directions : Directions (data H) where
  l _ := 0
  aY _ := 0
  kY w := H.ρ*(H.γ/2)*exp (H.γ/2*w.2.2)
  ml := measurable_const
  maY := measurable_const
  mkY := by fun_prop
  logV := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ae_of_all _ fun y => sec_change (sec_const univ (log (exp (H.γ*y))))
      MeasurableSet.univ (fun x _ => by rw [normalized H ht]) (fun _ _ => rfl)
  factor := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine ae_of_all _ fun x => ⟨sec_const univ ((1:ℝ)^2),
      sec_change (exponential (H.γ/2) H.ρ) MeasurableSet.univ (fun y _ => ?_)
        (fun _ _ => rfl)⟩
    rw [root H ht]
    change _ = H.ρ*1*_
    rw [mul_one]

theorem drift (w : Point) : (directions H).drift w = -H.κ*w.2.2 := by
  change (-H.κ*w.2.2-0/2)/1 = _
  ring

theorem mixed (ht : t ∈ Icc 0 H.T) (x y : ℝ) :
    (directions H).mixed (t,x,y) = H.ρ*(H.γ/2) := by
  rw [Directions.mixed,root H ht]
  exact mul_div_cancel_right₀ _ (exp_pos _).ne'

end Bergomi


end
end LSV.Calibration.V5
