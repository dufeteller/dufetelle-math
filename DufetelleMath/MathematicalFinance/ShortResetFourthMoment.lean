import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Fourth-moment and truncation bounds for the leading short-reset coefficient. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- One factor of the increment error and three factors of the increment
suffice in comparing the fourth powers. -/
theorem abs_fourthPower_sub_le (x y : ℝ) :
    |x^4-y^4| ≤ |x-y| * (|x|+|y|)^3 := by
  rw [show x^4-y^4 = (x-y)*((x+y)*(x^2+y^2)) by ring,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ x^2+y^2)]
  have hAbs : x^2+y^2 ≤ (|x|+|y|)^2 := by
    have h := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    nlinarith only [h,sq_abs x,sq_abs y]
  have h := mul_le_mul (abs_add_le x y) hAbs (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact h.trans_eq (by ring)

/-- This is the Hölder step that combines the strong error of the
Gaussian approximation and the fourth-moment budget of the log returns. -/
theorem abs_integral_fourthPower_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Z : Ω → ℝ} (hX : MemLp X 4 μ) (hZ : MemLp Z 4 μ) :
    |∫ ω, (X ω)^4-(Z ω)^4 ∂μ| ≤
      (∫ ω, |X ω-Z ω|^4 ∂μ)^(1/4:ℝ)*(∫ ω, (|X ω|+|Z ω|)^4 ∂μ)^(3/4:ℝ) := by
  let S := fun ω => |X ω|+|Z ω|
  let A := fun ω => |X ω-Z ω|
  let C := fun ω => (S ω)^3
  have hA : MemLp A 4 μ := (hX.sub hZ).abs
  have hS : MemLp S 4 μ := hX.abs.add hZ.abs
  have hExponent : ENNReal.ofReal (4/3:ℝ) = (4:ℝ≥0∞)/3 := by norm_num [ENNReal.ofReal_div_of_pos]
  have hC : MemLp C (ENNReal.ofReal (4/3:ℝ)) μ := by
    rw [hExponent]
    have h := hS.norm_rpow_div 3
    have hNorm (ω : Ω) : ‖S ω‖ = S ω := Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hPow (ω : Ω) : (S ω)^(3:ℝ) = (S ω)^3 := Real.rpow_natCast (S ω) 3
    simpa only [C,ENNReal.toReal_ofNat,hNorm,hPow] using h
  have hExp : Real.HolderConjugate 4 (4/3) := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hA₁ : MemLp A (ENNReal.ofReal (4:ℝ)) μ := by simpa using hA
  have hInt : Integrable (fun ω => A ω*C ω) μ := by
    have : ENNReal.HolderTriple (ENNReal.ofReal (4:ℝ)) (ENNReal.ofReal (4/3:ℝ)) 1 :=
      hExp.ennrealOfReal
    exact hA₁.integrable_mul hC
  have hApprox : Integrable (fun ω => (X ω)^4-(Z ω)^4) μ := by
    have hIntFourth (f : Ω → ℝ) (hf : MemLp f 4 μ) :
        Integrable (fun ω => (f ω)^4) μ := by
      apply (hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      apply ae_of_all
      intro ω
      change ‖f ω‖ ^ (4:ℝ) = (f ω)^4
      rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
      simp only [show 4 = (2:ℕ)*2 by decide,pow_mul,sq_abs]
    exact (hIntFourth X hX).sub (hIntFourth Z hZ)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hExp (f := A) (g := C)
    (ae_of_all μ (fun ω => abs_nonneg (X ω-Z ω)))
    (ae_of_all μ (fun ω => pow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)) hA₁ hC
  have hPow (ω : Ω) : (C ω)^(4/3:ℝ) = (S ω)^4 := by
    have hS₀ : 0 ≤ S ω := add_nonneg (abs_nonneg _) (abs_nonneg _)
    change ((S ω)^3)^(4/3:ℝ) = (S ω)^4
    rw [← Real.rpow_natCast (S ω) 3,← Real.rpow_mul hS₀]
    have he : (↑(3:ℕ):ℝ)*(4/3) = ↑(4:ℕ) := by norm_num
    rw [he,Real.rpow_natCast]
  have hBound := (abs_integral_le_integral_abs (μ := μ) (f := fun ω => (X ω)^4-(Z ω)^4)).trans
    (integral_mono_ae hApprox.abs hInt (ae_of_all μ (fun ω => abs_fourthPower_sub_le (X ω) (Z ω))))
  have hFourth (ω : Ω) : (A ω)^(4:ℝ) = |X ω-Z ω|^4 :=
    Real.rpow_natCast (A ω) 4
  exact hBound.trans (by simpa only [hPow,hFourth,S,show 1/(4/3:ℝ) = 3/4 by norm_num] using hH)

/-- The fourth-moment and increment error budgets yield the power
`h^(9/4)` before normalization by the square of the time step. -/
theorem abs_integral_fourthPower_sub_le_of_time_budgets
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Z : Ω → ℝ}
    (hX : MemLp X 4 μ) (hZ : MemLp Z 4 μ) {h A B : ℝ}
    (hh : 0 ≤ h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hStrong : (∫ ω, |X ω-Z ω|^4 ∂μ) ≤ A*h^3)
    (hMoment : (∫ ω, (|X ω|+|Z ω|)^4 ∂μ) ≤ B*h^2) :
    |∫ ω, (X ω)^4-(Z ω)^4 ∂μ| ≤ A^(1/4:ℝ)*B^(3/4:ℝ)*h^(9/4:ℝ) := by
  apply (abs_integral_fourthPower_sub_le hX hZ).trans
  have hW := mul_le_mul
    (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hStrong (by norm_num : 0 ≤ (1/4:ℝ)))
    (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hMoment (by norm_num : 0 ≤ (3/4:ℝ)))
    (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _)
    (Real.rpow_nonneg (mul_nonneg hA (pow_nonneg hh _)) _)
  refine hW.trans_eq ?_
  rw [Real.mul_rpow hA (pow_nonneg hh _),Real.mul_rpow hB (pow_nonneg hh _),
    ← Real.rpow_natCast h 3,← Real.rpow_mul hh,← Real.rpow_natCast h 2,← Real.rpow_mul hh]
  rw [show (↑(3:ℕ):ℝ)*(1/4) = 3/4 by norm_num,
    show (↑(2:ℕ):ℝ)*(3/4) = 3/2 by norm_num]
  rw [show A^(1/4:ℝ)*h^(3/4:ℝ)*(B^(3/4:ℝ)*h^(3/2:ℝ)) =
    A^(1/4:ℝ)*B^(3/4:ℝ)*(h^(3/4:ℝ)*h^(3/2:ℝ)) by ring]
  rw [← Real.rpow_add_of_nonneg hh (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num : 0 ≤ (3/2:ℝ)),
    show (3/4:ℝ)+3/2 = 9/4 by norm_num]

/-- Cutting the fourth power off at one incurs at most the sixth power
of the absolute return. -/
theorem fourthPower_truncation_error_le (x : ℝ) : x^4-min (x^4) 1 ≤ |x|^6 := by
  have hFourth : |x|^4 = x^4 := by
    simp only [show 4 = (2:ℕ)*2 by decide,pow_mul,sq_abs]
  by_cases hx : |x| ≤ 1
  · have h : x^4 ≤ 1 := by
      simpa only [hFourth,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 4
    rw [min_eq_left h,sub_self]
    positivity
  · have hx' : 1 ≤ |x| := le_of_not_ge hx
    have h : |x|^4 ≤ |x|^6 := pow_le_pow_right₀ hx' (by norm_num)
    rw [← hFourth]
    exact (sub_le_self _ (le_min (by positivity) zero_le_one)).trans h

end DufetelleMath.MathematicalFinance
