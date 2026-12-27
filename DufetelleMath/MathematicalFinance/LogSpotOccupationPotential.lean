/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The occupation potential for log spot in unit quadratic-variation time. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The exponentially weighted contribution from levels above the starting
point. -/
noncomputable def logSpotOccupationUpperTail (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp x * ∫ y in Ioi x, Real.exp (-y)*w y

/-- Solution of the Poisson equation for the Brownian generator with drift
minus one half, for a compactly supported weight. -/
noncomputable def logSpotOccupationPotential (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  2*((∫ y in Iic x, w y)+logSpotOccupationUpperTail w x)

/-- The lower cumulative integral of a continuous integrable function has derivative equal to that function. -/
theorem hasDerivAt_integral_Iic_of_continuous_integrable (w : ℝ → ℝ) (hc : Continuous w)
    (hi : Integrable w) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Iic z, w y) (w x) x := by
  have he (z : ℝ) : (∫ y in Iic z, w y) = (∫ y in Iic (0:ℝ), w y)+(∫ y in (0:ℝ)..z, w y) := by
    have h := intervalIntegral.integral_Iic_sub_Iic (a := (0:ℝ)) (b := z)
      hi.integrableOn hi.integrableOn
    linarith only [h]
  convert ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (∫ y in Iic (0:ℝ), w y)) using 1
  exact funext he

private theorem hasDerivAt_integral_Ioi (w : ℝ → ℝ) (hc : Continuous w)
    (hi : ∀ u : ℝ, IntegrableOn w (Ioi u)) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Ioi z, w y) (-w x) x := by
  have he (z : ℝ) : (∫ y in Ioi z, w y) = (∫ y in Ioi (0:ℝ), w y)-(∫ y in (0:ℝ)..z, w y) := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0:ℝ)) (b := z)
      (hi 0) (hi z)
    linarith only [h]
  convert ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub (∫ y in Ioi (0:ℝ), w y)) using 1
  exact funext he

theorem hasDerivAt_logSpotOccupationUpperTail (w : ℝ → ℝ) (hc : Continuous w)
    (hs : HasCompactSupport w) (x : ℝ) :
    HasDerivAt (logSpotOccupationUpperTail w) (logSpotOccupationUpperTail w x-w x) x := by
  let v := fun y => Real.exp (-y)*w y
  have hv : Continuous v := by dsimp only [v]; fun_prop
  have hvS : HasCompactSupport v := hs.mul_left
  have h := (Real.hasDerivAt_exp x).mul (hasDerivAt_integral_Ioi v hv
    (fun _ => (hv.integrable_of_hasCompactSupport hvS).integrableOn) x)
  convert h using 1
  · rfl
  · unfold logSpotOccupationUpperTail
    dsimp only [v]
    rw [mul_neg,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    ring

theorem hasDerivAt_logSpotOccupationPotential (w : ℝ → ℝ) (hc : Continuous w)
    (hs : HasCompactSupport w) (x : ℝ) :
    HasDerivAt (logSpotOccupationPotential w) (2*logSpotOccupationUpperTail w x) x := by
  have h := ((hasDerivAt_integral_Iic_of_continuous_integrable w hc (hc.integrable_of_hasCompactSupport hs) x).add
    (hasDerivAt_logSpotOccupationUpperTail w hc hs x)).const_mul 2
  convert h using 1
  · funext y
    simp only [logSpotOccupationPotential,Pi.add_apply,mul_comm (2:ℝ)]
  · ring

/-- The unit variance generator applied to the potential is minus the
occupation weight. Thus a variance clock multiplies this source by its
instantaneous speed. -/
theorem logSpotOccupationPotential_generator (w : ℝ → ℝ) (hc : Continuous w)
    (hs : HasCompactSupport w) (x q : ℝ) :
    q/2*(deriv (deriv (logSpotOccupationPotential w)) x-
      deriv (logSpotOccupationPotential w) x) = -q*w x := by
  have h : deriv (logSpotOccupationPotential w) = fun z => 2*logSpotOccupationUpperTail w z :=
    funext fun z => (hasDerivAt_logSpotOccupationPotential w hc hs z).deriv
  rw [h]
  rw [((hasDerivAt_logSpotOccupationUpperTail w hc hs x).const_mul 2).deriv]
  ring

/-- The occupation potential is nonnegative and has a uniform bound of
twice the integral of the weight. -/
theorem logSpotOccupationPotential_bounds (w : ℝ → ℝ) (hc : Continuous w)
    (hs : HasCompactSupport w) (hw : ∀ x, 0 ≤ w x) (x : ℝ) :
    0 ≤ logSpotOccupationPotential w x ∧ logSpotOccupationPotential w x ≤ 2*(∫ y, w y) := by
  let v := fun y => Real.exp (-y)*w y
  have hv : Continuous v := by dsimp only [v]; fun_prop
  have hvS : HasCompactSupport v := hs.mul_left
  have hInt : Integrable w volume := hc.integrable_of_hasCompactSupport hs
  have hVInt : Integrable v volume := hv.integrable_of_hasCompactSupport hvS
  have hA : 0 ≤ ∫ y in Iic x, w y := integral_nonneg hw
  have hTail :
      0 ≤ logSpotOccupationUpperTail w x ∧ logSpotOccupationUpperTail w x ≤ ∫ y in Ioi x, w y := by
    change 0 ≤ Real.exp x * (∫ y in Ioi x, v y) ∧
      Real.exp x * (∫ y in Ioi x, v y) ≤ ∫ y in Ioi x, w y
    rw [← integral_const_mul]
    refine ⟨integral_nonneg (fun y => mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hw y))),?_⟩
    apply setIntegral_mono_on (hVInt.const_mul _).integrableOn hInt.integrableOn measurableSet_Ioi
    intro y hy
    dsimp only [v]
    rw [← mul_assoc,← Real.exp_add]
    refine mul_le_of_le_one_left (hw y) (Real.exp_le_one_iff.mpr ?_)
    linarith only [show x < y from hy]
  unfold logSpotOccupationPotential
  refine ⟨mul_nonneg (by norm_num) (add_nonneg hA hTail.1),?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hInt.integrableOn hInt.integrableOn]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hTail.2 _) (by norm_num)

private theorem integrableOn_exp_magnitude (x M : ℝ) :
    IntegrableOn (fun y => M*Real.exp (-y)) (Ioi x) := by
  change Integrable (fun y => M*Real.exp (-y)) (volume.restrict (Ioi x))
  simpa only [neg_one_mul] using
    (integrableOn_exp_mul_Ioi (a := (-1:ℝ)) (by norm_num) x).const_mul M

private theorem integrableOn_weighted_upperTail
    (w : ℝ → ℝ) (hc : Continuous w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x : ℝ) :
    IntegrableOn (fun y => Real.exp (-y)*w y) (Ioi x) := by
  have hExp := integrableOn_exp_magnitude x M
  have hC : Continuous (fun y => Real.exp (-y)*w y) := by fun_prop
  apply hExp.mono' hC.aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM y) (Real.exp_nonneg _)

/-- The upper-tail derivative needs only a uniform bound on the weight. -/
theorem hasDerivAt_logSpotOccupationUpperTail_of_bounded
    (w : ℝ → ℝ) (hc : Continuous w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x : ℝ) :
    HasDerivAt (logSpotOccupationUpperTail w) (logSpotOccupationUpperTail w x-w x) x := by
  let v := fun y => Real.exp (-y)*w y
  have hC : Continuous v := by dsimp only [v]; fun_prop
  have h := (Real.hasDerivAt_exp x).mul
    (hasDerivAt_integral_Ioi v hC (integrableOn_weighted_upperTail w hc hM) x)
  convert h using 1
  · rfl
  · unfold logSpotOccupationUpperTail
    dsimp only [v]
    rw [mul_neg,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    ring

/-- The exponentially averaged weight is uniformly bounded by the
original sup norm, including noncompact settlement weights. -/
theorem abs_logSpotOccupationUpperTail_le
    (w : ℝ → ℝ) (hc : Continuous w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x : ℝ) :
    |logSpotOccupationUpperTail w x| ≤ M := by
  have hV := integrableOn_weighted_upperTail w hc hM x
  have hExp := integrableOn_exp_magnitude x M
  have hAux : |∫ y in Ioi x, Real.exp (-y)*w y| ≤ M*Real.exp (-x) := by
    calc
      _ ≤ ∫ y in Ioi x, ‖Real.exp (-y)*w y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi x, M*Real.exp (-y) := by
        exact integral_mono_ae hV.norm hExp (ae_of_all _ fun y => by
          change ‖Real.exp (-y)*w y‖ ≤ M*Real.exp (-y)
          rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs,mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM y) (Real.exp_nonneg _))
      _ = _ := by
        have hI := integral_exp_mul_Ioi (a := (-1:ℝ)) (by norm_num) x
        simp only [neg_one_mul,neg_div] at hI
        rw [integral_const_mul,hI]
        ring
  unfold logSpotOccupationUpperTail
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hAux (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

/-- The European payoff whose generator observes quadratic variation
weighted by `w`, normalized to zero at the initial log-forward. -/
noncomputable def weightedVarianceCurvePayoff (w : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  -2*(∫ z in x₀..x, logSpotOccupationUpperTail w z)

theorem hasDerivAt_weightedVarianceCurvePayoff
    (w : ℝ → ℝ) (hc : Continuous w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x₀ x : ℝ) :
    HasDerivAt (weightedVarianceCurvePayoff w x₀) (-2*logSpotOccupationUpperTail w x) x := by
  have hC : Continuous (logSpotOccupationUpperTail w) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_logSpotOccupationUpperTail_of_bounded w hc hM z).continuousAt
  exact (hC.integral_hasStrictDerivAt x₀ x).hasDerivAt.const_mul (-2)

/-- The generator exposure is exactly `q * w` under the physical variance clock. -/
theorem weightedVarianceCurvePayoff_generator
    (w : ℝ → ℝ) (hc : Continuous w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x₀ x q : ℝ) :
    q/2*(deriv (deriv (weightedVarianceCurvePayoff w x₀)) x-
      deriv (weightedVarianceCurvePayoff w x₀) x) = q*w x := by
  have he : deriv (weightedVarianceCurvePayoff w x₀) = fun z => -2*logSpotOccupationUpperTail w z :=
    funext fun z => (hasDerivAt_weightedVarianceCurvePayoff w hc hM x₀ z).deriv
  rw [he,((hasDerivAt_logSpotOccupationUpperTail_of_bounded w hc hM x).const_mul (-2)).deriv]
  ring

/-- The normalized European payoff grows at most linearly. -/
theorem abs_weightedVarianceCurvePayoff_le
    (w : ℝ → ℝ) (hc : Continuous w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x₀ x : ℝ) :
    |weightedVarianceCurvePayoff w x₀ x| ≤ 2*M*|x-x₀| := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
  have hL : LipschitzWith ⟨2*M,by positivity⟩ (weightedVarianceCurvePayoff w x₀) := by
    apply lipschitzOnWith_univ.mp
    apply convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_weightedVarianceCurvePayoff w hc hM x₀ z).hasDerivWithinAt)
    intro z _
    exact_mod_cast (show ‖-2*logSpotOccupationUpperTail w z‖ ≤ 2*M by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (abs_logSpotOccupationUpperTail_le w hc hM z) (by norm_num))
  have h := hL.dist_le_mul x x₀
  have hZero : weightedVarianceCurvePayoff w x₀ x₀ = 0 := by simp [weightedVarianceCurvePayoff]
  change dist (weightedVarianceCurvePayoff w x₀ x) (weightedVarianceCurvePayoff w x₀ x₀) ≤
    2*M*dist x x₀ at h
  simpa only [hZero,Real.dist_eq,sub_zero] using h

end DufetelleMath.MathematicalFinance
