import DufetelleMath.MathematicalFinance.CIRNonlinearRelativeCurrents
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The exact scalar marginal of the nonlinear horizontal CIR flux. -/

open MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The factor-marginal diagonal flux cancels the recalibrated denominator
exactly and retains only the original price density correction. -/
theorem cirRelativePriceProfile_factorMoment {Ω : Type*} [MeasurableSpace Ω]
    (γ : Measure Ω) (m u : Ω → ℝ) (h : ℝ)
    (hm : Integrable m γ) (hmu : Integrable (fun y => m y*u y) γ)
    (hMean : ∫ y, m y ∂γ = 1) (hDen : 1+(∫ y, m y*u y ∂γ) ≠ 0) :
    let p := ∫ y, u y ∂γ
    let R := (1+h)*(1+p)/(1+(∫ y, m y*u y ∂γ))
    (∫ y, m y*((1+u y)*R) ∂γ) = (1+h)*(1+p) := by
  intro p R
  have he : (fun y => m y*((1+u y)*R)) = fun y => R*(m y+m y*u y) := by
    funext y
    ring
  rw [he,integral_const_mul,integral_add hm hmu,hMean]
  exact div_mul_cancel₀ _ hDen

/-- After subtracting the reference and the terms linear in the market and
state increments, the marginal current is precisely the current of `a h p`.
Here `p` is the ordinary factor marginal of the relative state correction. -/
theorem cirRelativePriceMoment_current_remainder {a h p m : ℝ → ℝ} {x ax hx px L : ℝ}
    (ha : HasDerivAt a ax x) (hh : HasDerivAt h hx x) (hp : HasDerivAt p px x)
    (hDen : ∀ t, 1+m t ≠ 0) :
    let J (f : ℝ → ℝ) := (deriv f x+(1+L)*f x)/2
    J (fun t => a t*((1+h t)*(1+p t)/(1+m t))*(1+m t))-
      J a-J (fun t => a t*h t)-J (fun t => a t*p t) = J (fun t => a t*h t*p t) := by
  intro J
  have he : (fun t => a t*((1+h t)*(1+p t)/(1+m t))*(1+m t)) =
      fun t => a t+a t*h t+a t*p t+a t*h t*p t := by
    funext t
    calc
      _ = a t*((1+h t)*(1+p t)) := by rw [mul_assoc,div_mul_cancel₀ _ (hDen t)]
      _ = _ := by ring
  let prod₀ := ha.fun_mul hh
  let prod₁ := ha.fun_mul hp
  let prod₂ := prod₀.fun_mul hp
  have hSum : HasDerivAt (fun t => a t+a t*h t+a t*p t+a t*h t*p t)
      (ax+(ax*h x+a x*hx)+(ax*p x+a x*px)+((ax*h x+a x*hx)*p x+(a x*h x)*px)) x :=
    ((ha.add prod₀).add prod₁).add prod₂
  rw [he]
  dsimp only [J]
  rw [hSum.deriv,ha.deriv,prod₀.deriv,prod₁.deriv,prod₂.deriv]
  ring

/-- The nonlinear horizontal remainder has zero scalar marginal current on
physically centered states. -/
theorem cirCenteredRelativePriceMoment_current_remainder_zero {a h m : ℝ → ℝ} {x ax hx L : ℝ}
    (ha : HasDerivAt a ax x) (hh : HasDerivAt h hx x) (hDen : ∀ t, 1+m t ≠ 0) :
    let J (f : ℝ → ℝ) := (deriv f x+(1+L)*f x)/2
    J (fun t => a t*((1+h t)/(1+m t))*(1+m t))-
      J a-J (fun t => a t*h t) = 0 := by
  intro J
  have h := cirRelativePriceMoment_current_remainder (p := fun _ => 0) (L := L)
    ha hh (hasDerivAt_const x (0 : ℝ)) hDen
  simpa only [add_zero,mul_one,mul_zero,deriv_const,zero_add,zero_div,sub_zero] using h

end DufetelleMath.MathematicalFinance
