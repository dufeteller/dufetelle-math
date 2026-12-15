import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Exact Fourier coefficients of the put derivative with respect to the
log return on a finite period. -/

open MeasureTheory Set Complex
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The derivative of the put in log spot has the closed Fourier
coefficient used by the spot-dependent tangent calculation. -/
theorem putLogSlope_fourier_coefficient {L k : ℝ} (hL : 0 < L)
    (hkL : -L ≤ k) (hkR : k ≤ L) (n : ℤ) :
    let v := (n:ℝ)*Real.pi/L
    (∫ x in (-L)..L, (Iio k).indicator (fun z : ℝ => -Complex.exp ((1-I*(v:ℂ))*(z:ℂ))) x)/
        (2*(L:ℂ)) =
      -(Complex.exp ((1-I*(v:ℂ))*(k:ℂ))-(-1:ℂ)^n*(Real.exp (-L):ℂ))/(2*(L:ℂ)*(1-I*(v:ℂ))) := by
  intro v
  let c : ℂ := 1-I*(v:ℂ)
  have hc : c ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [c,Complex.mul_re] at hh
  have hs : Ioc (-L) L ∩ Iio k = Ioo (-L) k := by
    ext x
    simp only [mem_inter_iff,mem_Ioc,mem_Iio,mem_Ioo]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hkR⟩,h.2⟩⟩
  have hExp : Complex.exp (c*((-L:ℝ):ℂ)) = (-1:ℂ)^n*(Real.exp (-L):ℂ) := by
    have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have he : c*((-L:ℝ):ℂ) = (n:ℂ)*((Real.pi:ℂ)*I)+((-L:ℝ):ℂ) := by
      dsimp only [c,v]
      push_cast
      field_simp [hLc]
      ring
    rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_pi_mul_I,Complex.ofReal_exp]
  change ((∫ x in (-L)..L, (Iio k).indicator (fun z : ℝ => -Complex.exp (c*(z:ℂ))) x)/
    (2*(L:ℂ))) = _
  rw [intervalIntegral.integral_of_le (by linarith),setIntegral_indicator measurableSet_Iio,hs,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hkL,
    intervalIntegral.integral_neg,integral_exp_mul_complex hc,hExp]
  change _ = -(Complex.exp (c*(k:ℂ))-(-1:ℂ)^n*(Real.exp (-L):ℂ))/(2*(L:ℂ)*c)
  have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp [hc,hLc]

end DufetelleMath.MathematicalFinance
