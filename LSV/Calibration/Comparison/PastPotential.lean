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


import LSV.Calibration.Comparison.HeatPotential

/-! # A causal heat test with terminal energy

Testing the equation in the opposite direction changes the signs
of all fluxes and produces a terminal term. See docs/PAST_POTENTIAL.md.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.PastPotential
open LSV.Calibration.Comparison.HeatPotential

theorem terminal_bound {d p : ℝ} (hp : 0 ≤ p) (hd : p ≤ d) (v : ℝ) :
    ψ d p * v^2 ≤ 2*d^2*v^2 :=
  mul_le_mul_of_nonneg_right (bounds hp hd).2.1 (sq_nonneg _)

/-- Reverse the three flux signs in the original absorption lemma. -/
theorem reversed_absorption {d p : ℝ} (hp : 0 ≤ p) (hd : p ≤ d)
    (x v a b j l s : ℝ) :
    remainder d p x v a b (-j) (-l) (-s) ≤ 6*d^2*cost v a b j l s := by
  simpa only [cost, neg_sq] using absorption hp hd x v a b (-j) (-l) (-s)

/-- Potential control from the integrated test identity. -/
theorem causal_estimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℝ} (hd : 0 < d) {p x h v a b j l s : Ω → ℝ}
    (hp : ∀ᵐ z ∂μ, p z ∈ Set.Icc (0:ℝ) d)
    (hh : ∀ᵐ z ∂μ, 0 ≤ h z)
    (hi : Integrable (fun z => h z*v z^2) μ)
    (hc : Integrable (fun z => cost (v z) (a z) (b z) (j z) (l z) (s z)) μ)
    (hr : Integrable (fun z => remainder d (p z) (x z) (v z) (a z) (b z)
      (-(j z)) (-(l z)) (-(s z)) - (2*d-p z)*h z*v z^2) μ)
    {T : ℝ} (balance : -(2*d^2*T) ≤ ∫ z, remainder d (p z) (x z) (v z) (a z) (b z)
      (-(j z)) (-(l z)) (-(s z)) - (2*d-p z)*h z*v z^2 ∂μ) :
    (∫ z, h z*v z^2 ∂μ) ≤ 2*d*T + 6*d*(∫ z, cost (v z) (a z) (b z) (j z) (l z) (s z) ∂μ) := by
  have he := integral_mono_ae hr ((hc.const_mul (6*d^2)).sub (hi.const_mul d)) (by
    filter_upwards [hp,hh] with z hz hn
    simp only [Pi.sub_apply]
    have ha := reversed_absorption hz.1 hz.2 (x z) (v z) (a z) (b z) (j z) (l z) (s z)
    linarith only [ha, mul_le_mul_of_nonneg_right (bounds hz.1 hz.2).2.2.1
      (show 0 ≤ h z*v z^2 by positivity)])
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hc.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul] at he
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,balance]


/-- The two potentials can control separate parts of the loss. -/
theorem split_loss {E T C a b X Y : ℝ} (he : 0 ≤ E) (ht : T ≤ E)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : X ≤ 2*a*T+6*a*C*E) (hf : Y ≤ 6*b*C*E) :
    X+Y ≤ (2+6*C)*(a+b)*E := by
  linarith only [mul_le_mul_of_nonneg_left ht ha,hp,hf,mul_nonneg hb he]

/-- The factor price score u has zero ordinary mean. The centering
constant m is its tilted mean. The mixed splitting uses that same
center before Young's inequality. -/
theorem entropy_principal (s h ρ u v m : ℝ) :
    s^2*u*(u-m)+h^2*v^2+4*ρ*s*h*v*(u-m/2)-2*ρ*s*h*u*v =
      (s*(u-m))^2+(h*v)^2+2*ρ*(s*(u-m))*(h*v)+m*s^2*(u-m) := by
  ring

/-- Scalar entropy loss over a backward heat window after moving the
two spatial derivatives to the heat kernel. -/
theorem entropy_window {I c E₀ E₁ R B C a b d : ℝ} (hc : 0 < c)
    (he : c*I ≤ E₀-E₁+R+B+C)
    (hf : E₀-E₁ ≤ a) (hr : R ≤ b) (hs : B+C ≤ d) :
    I ≤ (a+b+d)/c := by
  rw [le_div_iff₀ hc]
  linarith

end LSV.Calibration.Comparison.PastPotential
