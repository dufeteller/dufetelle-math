import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

private theorem hasDerivAt_integral_Iic (w : ℝ → ℝ) (hc : Continuous w)
    (hi : Integrable w) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Iic z, w y) (w x) x := by
  have he (z : ℝ) : (∫ y in Iic z, w y) = (∫ y in Iic (0:ℝ), w y)+(∫ y in (0:ℝ)..z, w y) := by
    have h := intervalIntegral.integral_Iic_sub_Iic (a := (0:ℝ)) (b := z)
      hi.integrableOn hi.integrableOn
    linarith only [h]
  convert ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (∫ y in Iic (0:ℝ), w y)) using 1
  exact funext he

private theorem hasDerivAt_integral_Ioi (w : ℝ → ℝ) (hc : Continuous w)
    (hi : Integrable w) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Ioi z, w y) (-w x) x := by
  have he (z : ℝ) : (∫ y in Ioi z, w y) = (∫ y in Ioi (0:ℝ), w y)-(∫ y in (0:ℝ)..z, w y) := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0:ℝ)) (b := z)
      hi.integrableOn hi.integrableOn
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
    (hv.integrable_of_hasCompactSupport hvS) x)
  convert h using 1
  · rfl
  · unfold logSpotOccupationUpperTail
    dsimp only [v]
    rw [mul_neg,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    ring

theorem hasDerivAt_logSpotOccupationPotential (w : ℝ → ℝ) (hc : Continuous w)
    (hs : HasCompactSupport w) (x : ℝ) :
    HasDerivAt (logSpotOccupationPotential w) (2*logSpotOccupationUpperTail w x) x := by
  have h := ((hasDerivAt_integral_Iic w hc (hc.integrable_of_hasCompactSupport hs) x).add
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

end DufetelleMath.MathematicalFinance
