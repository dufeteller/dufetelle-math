/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of integrals with a moving singular bound

Subtract the change of the upper envelope from the absolute difference
and take the positive part. This leaves a fixed integrable majorant.
-/

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

theorem continuous_integral_of_moving_bound {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Y] {μ : Measure Y}
    (f g : X → Y → ℝ) (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Integrable (g x) μ)
    (hb : ∀ x, ∀ᵐ y ∂μ, |f x y| ≤ g x y)
    (hc : Continuous (fun x => ∫ y, g x y ∂μ))
    (hl : ∀ x, ∀ᵐ y ∂μ, ContinuousAt (fun z => f z y) x ∧ ContinuousAt (fun z => g z y) x) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi (z : X) := (hg z).mono' (hf z).aestronglyMeasurable (hb z)
  let r (z : X) (y : Y) := max (|f z y - f x y| - (g z y - g x y)) 0
  have hr (z : X) : Integrable (r z) μ :=
    (((hi z).sub (hi x)).abs.sub ((hg z).sub (hg x))).pos_part
  have ht : ContinuousAt (fun z => ∫ y, r z y ∂μ) x := by
    refine continuousAt_of_dominated (.of_forall fun z => (hr z).aestronglyMeasurable)
      ?_ ((hg x).const_mul 2) ?_
    · refine .of_forall fun z => ?_
      filter_upwards [hb z,hb x] with y hz hy
      rw [Real.norm_of_nonneg (show 0 ≤ r z y from le_max_right _ _)]
      refine max_le ?_ ?_ <;> linarith [abs_sub (f z y) (f x y),abs_nonneg (f x y)]
    filter_upwards [hl x] with y hy
    exact ((hy.1.sub continuousAt_const).abs.sub
      (hy.2.sub continuousAt_const)).max continuousAt_const
  have hlim : Tendsto (fun z => (∫ y, r z y ∂μ) +
      ((∫ y, g z y ∂μ)-(∫ y, g x y ∂μ))) (𝓝 x) (𝓝 0) := by
    have he : (∫ y, r x y ∂μ) = 0 := by simp [r]
    simpa only [he,sub_self,add_zero] using
      ht.tendsto.add ((hc.tendsto x).sub_const (∫ y, g x y ∂μ))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) hlim
  rw [Real.dist_eq,← integral_sub (hi z) (hi x),← integral_sub' (hg z) (hg x),
    ← integral_add (hr z) ((hg z).sub (hg x))]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hi z).sub (hi x)).abs
    ((hr z).add ((hg z).sub (hg x)))) ?_)
  intro y
  exact sub_le_iff_le_add.mp (le_max_left _ _)

end
end LSV.Calibration.V5
