/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! Integer price bands and comparison with the translated exponential windows. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

/-- The square of the translated exponential window in the uniformly
local price norm. -/
noncomputable def noncompactPriceWindowSq (n : ℤ) (x : ℝ) : ℝ :=
  Real.exp (-2*Real.sqrt (1+(x-(n:ℝ))^2))

/-- On the window's own band it is bounded below, and on every other
band it decays geometrically with the distance to that band. -/
theorem noncompactPriceWindowSq_band_bounds (n k : ℤ) {x : ℝ}
    (hx : x ∈ Ico (k:ℝ) ((k:ℝ)+1)) :
    noncompactPriceWindowSq n x ≤ Real.exp (2-2*|(k:ℝ)-n|) ∧
      (k = n → Real.exp (-2*Real.sqrt 2) ≤ noncompactPriceWindowSq n x) := by
  have hAbs : |x-(k:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have hSpace : |x-(n:ℝ)| ≤ Real.sqrt (1+(x-(n:ℝ))^2) := by
    rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    linarith
  have hTri : |(k:ℝ)-n| ≤ |x-(n:ℝ)|+1 := by
    have hEq : (k:ℝ)-n = (k-x)+(x-n) := by ring
    rw [hEq]
    have h := abs_add_le ((k:ℝ)-x) (x-(n:ℝ))
    rw [abs_sub_comm (k:ℝ) x] at h
    linarith
  constructor
  · apply Real.exp_le_exp.mpr
    linarith
  · intro hk
    subst k
    have hW : Real.sqrt (1+(x-(n:ℝ))^2) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      have h := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      rw [sq_abs] at h
      linarith
    exact Real.exp_le_exp.mpr (by linarith)

/-- The first price derivative of a translated exponential window has
a uniform relative bound, independent of the band index. -/
theorem noncompactPriceWindowSq_relative_deriv (n : ℤ) (x : ℝ) :
    deriv (noncompactPriceWindowSq n) x =
      (-2*(x-(n:ℝ))/Real.sqrt (1+(x-(n:ℝ))^2))*noncompactPriceWindowSq n x ∧
      |deriv (noncompactPriceWindowSq n) x| ≤ 2*noncompactPriceWindowSq n x := by
  let r := fun z : ℝ => z-(n:ℝ)
  let v := fun z : ℝ => 1+(r z)^2
  have hV : 0 < v x := by dsimp only [v]; positivity
  have hv : HasDerivAt v (2*r x) x := by
    have hr : HasDerivAt r 1 x := (hasDerivAt_id x).sub_const _
    simpa [v] using (hr.fun_pow 2).const_add 1
  have hExp := ((hv.sqrt hV.ne').const_mul (-2)).exp
  have hDeriv : deriv (noncompactPriceWindowSq n) x =
      (-2*r x/Real.sqrt (v x))*noncompactPriceWindowSq n x := by
    change deriv (fun z => Real.exp (-2*Real.sqrt (v z))) x = _
    rw [hExp.deriv]
    change Real.exp (-2*Real.sqrt (v x)) * (-2*(2*r x/(2*Real.sqrt (v x)))) =
      (-2*r x/Real.sqrt (v x)) * Real.exp (-2*Real.sqrt (v x))
    field_simp
  refine ⟨hDeriv,?_⟩
  have hp : 0 < noncompactPriceWindowSq n x := Real.exp_pos _
  rw [hDeriv,abs_mul,abs_of_pos hp]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [abs_div,abs_of_pos (Real.sqrt_pos.2 hV),abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hV)).2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.le_sqrt (abs_nonneg _) hV.le,sq_abs]
  dsimp only [v]
  linarith

private theorem summable_noncompactPriceWindowSq_band_envelope :
    Summable (fun k : ℤ => Real.exp (2-2*|(k:ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have h : Summable (fun k : ℕ => Real.exp 2 * (Real.exp (-2))^k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have he (k : ℕ) : Real.exp (2-2*(k:ℝ)) = Real.exp 2 * (Real.exp (-2))^k := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  exact ⟨h.congr (by intro k; simpa only [Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg k)] using (he k).symm),
    h.congr (by intro k; simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,
      abs_of_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg k)] using (he k).symm)⟩

/-- At order zero, the uniform bound of the windowed integrals and the
uniform bound of the integrals on integer price bands control each
other. The argument works with additional time and factor variables
through any measurable price coordinate. -/
theorem noncompactPriceWindowSq_uniform_integral_comparison
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {price : X → ℝ} (hp : Measurable price)
    (f : X → ℝ≥0∞) :
    let W := fun n : ℤ => ∫⁻ a, ENNReal.ofReal (noncompactPriceWindowSq n (price a))*f a ∂μ
    let B := fun n : ℤ => ∫⁻ a in price ⁻¹' Ico (n:ℝ) ((n:ℝ)+1), f a ∂μ
    ∃ C ≠ ∞, (∀ n, B n ≤ ENNReal.ofReal (Real.exp (2*Real.sqrt 2))*W n) ∧
      ∀ M : ℝ≥0∞, (∀ n, B n ≤ M) → ∀ n, W n ≤ C*M := by
  intro W B
  let C := ∑' k : ℤ, ENNReal.ofReal (Real.exp (2-2*|(k:ℝ)|))
  refine ⟨C,summable_noncompactPriceWindowSq_band_envelope.tsum_ofReal_ne_top,?_,?_⟩
  · intro n
    let c := ENNReal.ofReal (Real.exp (2*Real.sqrt 2))
    let w := fun a => ENNReal.ofReal (noncompactPriceWindowSq n (price a))*f a
    let s := price ⁻¹' Ico (n:ℝ) ((n:ℝ)+1)
    have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hLocal : ∀ a ∈ s, f a ≤ c*w a := by
      intro a ha
      have h₀ : ENNReal.ofReal (Real.exp (-2*Real.sqrt 2)) ≤
          ENNReal.ofReal (noncompactPriceWindowSq n (price a)) :=
        ENNReal.ofReal_le_ofReal ((noncompactPriceWindowSq_band_bounds n n ha).2 rfl)
      have he : c * ENNReal.ofReal (Real.exp (-2*Real.sqrt 2)) = 1 := by
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        have hz : 2*Real.sqrt 2 + -2*Real.sqrt 2 = 0 := by ring
        rw [hz,Real.exp_zero,ENNReal.ofReal_one]
      calc
        f a = (c * ENNReal.ofReal (Real.exp (-2*Real.sqrt 2))) * f a := by rw [he,one_mul]
        _ ≤ c*w a := by
          dsimp only [w]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (zero_le : 0 ≤ c)) (zero_le : 0 ≤ f a)
    calc
      B n ≤ ∫⁻ a in s, c*w a ∂μ := setLIntegral_mono' (hp measurableSet_Ico) hLocal
      _ = c * ∫⁻ a in s, w a ∂μ := lintegral_const_mul' _ _ hc
      _ ≤ c * W n := mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self le_rfl) (zero_le : 0 ≤ c)
  · intro M hM n
    let s := fun k : ℤ => price ⁻¹' Ico (k:ℝ) ((k:ℝ)+1)
    let D := fun k : ℤ => ENNReal.ofReal (Real.exp (2-2*|(k:ℝ)-n|))
    let w := fun a => ENNReal.ofReal (noncompactPriceWindowSq n (price a))*f a
    have hCover : ⋃ k : ℤ, s k = univ := by
      ext a
      refine ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ?_⟩
      exact ⟨⌊price a⌋,Int.floor_le _,Int.lt_floor_add_one _⟩
    have hBound (k : ℤ) : (∫⁻ a in s k, w a ∂μ) ≤ D k * M := by
      calc
        _ ≤ ∫⁻ a in s k, D k * f a ∂μ := setLIntegral_mono' (hp measurableSet_Ico)
          (fun a ha => mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal ((noncompactPriceWindowSq_band_bounds n k ha).1)) (zero_le : 0 ≤ f a))
        _ = D k * B k := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := mul_le_mul_of_nonneg_left (hM k) (zero_le : 0 ≤ D k)
    have hSum : ∑' k, D k = C := by
      change ∑' k : ℤ, ENNReal.ofReal (Real.exp (2-2*|(k:ℝ)-n|)) = _
      simp_rw [← Int.cast_sub]
      exact (Equiv.subRight n).tsum_eq (fun k : ℤ => ENNReal.ofReal (Real.exp (2-2*|(k:ℝ)|)))
    calc
      W n = ∫⁻ a in ⋃ k : ℤ, s k, w a ∂μ := by rw [hCover,Measure.restrict_univ]
      _ ≤ ∑' k, ∫⁻ a in s k, w a ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' k, D k*M := ENNReal.tsum_le_tsum hBound
      _ = C * M := by rw [ENNReal.tsum_mul_right,hSum]

end DufetelleMath.MathematicalFinance
