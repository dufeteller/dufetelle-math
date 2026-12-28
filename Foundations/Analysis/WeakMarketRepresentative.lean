/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakDerivativeSections
import Foundations.Analysis.LpTopAnalytic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Bounded continuous representatives of weak scalar market derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable (f g : Lp ℝ ⊤ (volume : Measure ℝ))
    (h : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      (∫ x, g x * β x) = -(∫ x, f x * deriv β x))

include h

private theorem weakMarketPrimitive :
    ∃ c : ℝ, f =ᵐ[volume] (fun x => c + ∫ y in 0..x, g y) ∧
      Continuous (fun x => c + ∫ y in 0..x, g y) := by
  have hf := (Lp.memLp f).locallyIntegrable le_top
  have hg := (Lp.memLp g).locallyIntegrable le_top
  obtain ⟨c,he,_,_⟩ := LSV.weak_derivative_has_ac_representative f g hf hg h
  have hg' (a b : ℝ) : IntervalIntegrable g volume a b :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  exact ⟨c,he,continuous_const.add (intervalIntegral.continuous_primitive hg' 0)⟩

/-- The locally absolutely continuous representative has the original essential
supremum as a bound at every price, including the exceptional set. -/
theorem exists_boundedContinuous_of_weakMarketDerivative :
    ∃ F : BoundedContinuousFunction ℝ ℝ, f =ᵐ[volume] ⇑F ∧ ‖F‖ ≤ ‖f‖ := by
  obtain ⟨c,he,hc⟩ := weakMarketPrimitive f g h
  let u := fun x => c + ∫ y in 0..x, g y
  have ha : (fun x => min ‖u x‖ ‖f‖) =ᵐ[volume] fun x => ‖u x‖ := by
    filter_upwards [he,ae_norm_le_norm_LpTop volume f] with x hx hfx
    exact min_eq_left ((congrArg norm hx.symm).trans_le hfx)
  have heq := ((hc.norm.min (continuous_const (y := ‖f‖))).ae_eq_iff_eq volume hc.norm).mp ha
  have hb (x : ℝ) : ‖u x‖ ≤ ‖f‖ := min_eq_left_iff.mp (congrFun heq x)
  let F : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨u,hc⟩ (‖f‖+‖f‖) (fun x y => by
      refine (dist_triangle (u x) 0 (u y)).trans ?_
      simpa only [dist_zero_right,dist_zero_left] using add_le_add (hb x) (hb y))
  exact ⟨F,he,(BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr hb⟩

/-- Continuous representatives of two consecutive weak coordinates satisfy
the ordinary derivative identity at every real price. -/
theorem hasDerivAt_of_weakMarketDerivative (F G : BoundedContinuousFunction ℝ ℝ)
    (hf : f =ᵐ[volume] ⇑F) (hg : g =ᵐ[volume] ⇑G) (x : ℝ) :
    HasDerivAt (fun y => F y) (G x) x := by
  obtain ⟨c,he,hc⟩ := weakMarketPrimitive f g h
  have heq := (F.continuous.ae_eq_iff_eq volume hc).mp (hf.symm.trans he)
  have hF : (fun y => F y) = (fun y => c + ∫ t in 0..y, G t) := by
    funext y
    refine (congrFun heq y).trans (congrArg (c + ·) ?_)
    exact intervalIntegral.integral_congr_ae (hg.mono fun _ ht _ => ht)
  rw [hF]
  exact (intervalIntegral.integral_hasDerivAt_right (G.continuous.intervalIntegrable 0 x)
    G.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter G.continuous.continuousAt).const_add c

end DufetelleMath.Analysis
