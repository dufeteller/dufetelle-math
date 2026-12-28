/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


/-! # A parabolic potential test for the loss in a moving metric

The input balance is the weak equation tested with a concave quadratic
function of a backward heat potential. See docs/HEAT_POTENTIAL.md for
its derivation, approximation and application to calibrated laws.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.HeatPotential

noncomputable def ψ (d p : ℝ) := 2*d*p-p^2/2

/-- Chain rule after expansion, with the favorable gradient square. -/
theorem chain {t xx h : ℝ} (he : -t-xx = h) (d p x : ℝ) :
    -(2*d-p)*t-((2*d-p)*xx-x^2) = (2*d-p)*h+x^2 := by
  rw [← he]
  ring

theorem bounds {d p : ℝ} (hp : 0 ≤ p) (hd : p ≤ d) :
    0 ≤ ψ d p ∧ ψ d p ≤ 2*d^2 ∧ d ≤ 2*d-p ∧ 2*d-p ≤ 2*d := by
  unfold ψ
  have hn := hp.trans hd
  refine ⟨?_,?_,by linarith,by linarith⟩
  · nlinarith
  · nlinarith

/-- Remainder after moving both divergences off the fluxes. -/
noncomputable def remainder (d p x v a b j l s : ℝ) :=
  ψ d p*(-a*j-b*l+v*s)+(2*d-p)*x*v*(2*a-j) -
    x^2*v^2

noncomputable def cost (v a b j l s : ℝ) := v^2+a^2+b^2+j^2+l^2+s^2

theorem absorption {d p : ℝ} (hp : 0 ≤ p) (hd : p ≤ d)
    (x v a b j l s : ℝ) :
    remainder d p x v a b j l s ≤ 6*d^2*cost v a b j l s := by
  obtain ⟨h0,h1,h2,h3⟩ := bounds hp hd
  have hn := hp.trans hd
  have hc : 0 ≤ cost v a b j l s := by unfold cost; positivity
  have ha : 2*(-a*j-b*l+v*s) ≤ cost v a b j l s := by
    unfold cost
    linarith [sq_nonneg (a+j),sq_nonneg (b+l),sq_nonneg (v-s)]
  have hb : (2*a-j)^2 ≤ 5*cost v a b j l s := by
    unfold cost
    linarith [sq_nonneg (a+2*j),sq_nonneg v,sq_nonneg b,sq_nonneg l,sq_nonneg s]
  have hh : (2*d-p)^2 ≤ 4*d^2 := by nlinarith
  have hz : (2*d-p)*x*v*(2*a-j)-x^2*v^2 ≤ 5*d^2*cost v a b j l s := by
    linarith only [sq_nonneg (2*x*v-(2*d-p)*(2*a-j)),
      mul_le_mul hh hb (sq_nonneg _) (by positivity)]
  unfold remainder
  linarith only [hz,mul_le_mul_of_nonneg_left ha h0,mul_le_mul_of_nonneg_right h1 hc]

/-- Potential control from the integrated test identity. -/
theorem potential_estimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℝ} (hd : 0 < d) {p x h v a b j l s : Ω → ℝ}
    (hp : ∀ᵐ z ∂μ, p z ∈ Set.Icc (0:ℝ) d)
    (hh : ∀ᵐ z ∂μ, 0 ≤ h z)
    (hi : Integrable (fun z => h z*v z^2) μ)
    (hc : Integrable (fun z => cost (v z) (a z) (b z) (j z) (l z) (s z)) μ)
    (hr : Integrable (fun z => remainder d (p z) (x z) (v z) (a z) (b z)
      (j z) (l z) (s z) - (2*d-p z)*h z*v z^2) μ)
    (balance : 0 ≤ ∫ z, remainder d (p z) (x z) (v z) (a z) (b z)
      (j z) (l z) (s z) - (2*d-p z)*h z*v z^2 ∂μ) :
    (∫ z, h z*v z^2 ∂μ) ≤ 6*d*(∫ z, cost (v z) (a z) (b z) (j z) (l z) (s z) ∂μ) := by
  have he := integral_mono_ae hr ((hc.const_mul (6*d^2)).sub (hi.const_mul d)) (by
    filter_upwards [hp,hh] with z hz hn
    simp only [Pi.sub_apply]
    have ha := absorption hz.1 hz.2 (x z) (v z) (a z) (b z) (j z) (l z) (s z)
    linarith only [ha, mul_le_mul_of_nonneg_right (bounds hz.1 hz.2).2.2.1
      (show 0 ≤ h z*v z^2 by positivity)])
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hc.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul] at he
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,balance]

/-- Slab closure, with no division by the energy. -/
theorem zero_energy {E H C d t : ℝ} (he : 0 ≤ E) (hc : 0 ≤ C)
    (h : E ≤ C*(t*E+H)) (hp : H ≤ 6*d*C*E)
    (hs : C*(t+6*d*C) < 1) : E = 0 := by
  by_contra hn
  have hpos := lt_of_le_of_ne he (Ne.symm hn)
  linarith only [h, mul_le_mul_of_nonneg_left hp hc, mul_lt_mul_of_pos_right hs hpos]

end LSV.Calibration.Comparison.HeatPotential
