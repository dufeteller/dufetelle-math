/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiPerturb

/-!
# The exponential modes are true martingales on the full finite horizon
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

open LSV.Interval (Point Cylinder Profile UpperCut cutoff cutoff_antitone primitive primitive_bounds plateauTest)
open LSV.Interval.Clock (Paths)
open ProbabilityTheory
namespace Bergomi
variable {H : Inputs} {s t x y a b r c l : ℝ}

variable {P : Potential (data H)} {D : Directions (data H)} {A : Target (data H)}
  {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  (S : Solution A B μ Q)

variable (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
  {s t : Icc (0:ℝ) (data H).T} {E : Set (Paths (data H).T)}


def signal (H : Inputs) (a : ℝ) (t : Icc (0:ℝ) (data H).T) (z : Paths (data H).T) :=
  mode H a (t.val,(z t).2)

theorem mode_cont (H : Inputs) (a : ℝ) : Continuous (mode H a) := by
  unfold mode frequency
  fun_prop

theorem affine_constant {x y u v : ℝ} (h : ∀ b : ℝ, x + b*u ≤ y + b*v) : u = v := by
  by_contra hn
  specialize h ((y-x+1)/(u-v))
  have he := div_mul_cancel₀ (y-x+1) (sub_ne_zero.mpr hn)
  linarith only [h,he]

include hs

theorem signal_int (a : ℝ) (t : Icc (0:ℝ) (data H).T) :
    Integrable (signal H a t) S.law.toMeasure := by
  obtain ⟨G,C,_,hg⟩ := dominated H a
  refine ((integrable_const 1).fun_add ((G.integrable S hs t).const_mul C)).mono'
    ((mode_cont H a).measurable.comp (measurable_const.prodMk
      (ContinuousMap.measurable_eval t).snd)).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  change ‖mode H a (t.val,(z t).2)‖ ≤ 1 + C*G.u (t.val,(z t).2)
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < mode H a _ from exp_pos _)]
  nlinarith only [sq_nonneg (mode H a (t.val,(z t).2)-1),hg t.val t.2 (z t).2,
    sq_nonneg (mode H a (t.val,(z t).2))]

theorem signal_event (a : ℝ) (hst : s ≤ t)
    (hE : MeasurableSet[natural (data H) S.law s] E) :
    (∫ z in E, signal H a t z ∂S.law.toMeasure) =
      ∫ z in E, signal H a s z ∂S.law.toMeasure := by
  obtain ⟨G,C,hc,hg⟩ := dominated H a
  obtain ⟨_,A,hA,hEA⟩ := hE
  rw [Measure.restrict_congr_set hEA]
  refine affine_constant (x := ∫ z in A, G.read t z ∂S.law.toMeasure)
    (y := ∫ z in A, G.read s z ∂S.law.toMeasure) (fun b => ?_)
  let J := perturb G hc hg b
  have he (r : Icc (0:ℝ) (data H).T) :
      (∫ z in A, J.read r z ∂S.law.toMeasure) =
        (∫ z in A, G.read r z ∂S.law.toMeasure) +
        b*(∫ z in A, signal H a r z ∂S.law.toMeasure) +
        (∫ _ in A, b^2*C/2 ∂S.law.toMeasure) := by
    have hu := (G.integrable S hs r).integrableOn (s := A)
    have hv := ((signal_int S hs a r).const_mul b).integrableOn (s := A)
    rw [← integral_const_mul,← integral_add hu hv,
      ← integral_add (hu.fun_add hv) (integrable_const _)]
    rfl
  have hh := (J.event S hst hA (J.integrable S hs s)).2
  rw [he,he] at hh
  exact le_of_add_le_add_right hh

end Bergomi


end
end LSV.Calibration.V5
