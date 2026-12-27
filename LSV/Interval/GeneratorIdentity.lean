/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GeneratorTests

/-!
# Identification of the finite equations with the calibrated generator

The same conditional law defines the coefficients and the averages.
The price density, the tilted density and the geometric mean account
respectively for factor derivatives, price derivatives and the mixed term.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

namespace Fibre
variable (f : Fibre P)

def variance (x y : ℝ) := d.a (f.t,x) * d.weight f.t x f.law y

def action (φ : InteriorTest d) (x y : ℝ) :=
  f.variance x y / 2 * (φ.dx.dx.φ (x,y) - φ.dx.φ (x,y)) +
  d.b (f.t,x,y) * φ.dy.φ (x,y) +
  d.eta (f.t,x,y)^2 / 2 * φ.dy.dy.φ (x,y) +
  d.rho (f.t,x,y) * d.eta (f.t,x,y) * sqrt (f.variance x y) * φ.dx.dy.φ (x,y)

theorem flux_mix (x y : ℝ) :
    f.flux x .mixed y = f.u y * sqrt (d.weight f.t x f.law y) := by
  change sqrt (f.u y * (f.u y * d.weight f.t x f.law y)) = _
  rw [← mul_assoc, ← sq, sqrt_mul (sq_nonneg _), sqrt_sq (f.u_pos _).le]

theorem integrable_of_mul {k : ℝ → ℝ} (hi : Integrable (fun y => f.u y * k y) d.factor) :
    Integrable k f.law := by
  apply (integrable_tilted_iff f.integrable_exp k).mpr
  apply (hi.const_mul f.Z).congr
  refine ae_of_all _ fun y => ?_
  change f.Z * (exp (f.exponent y) / f.Z * k y) = exp (f.exponent y) * k y
  rw [← mul_assoc,mul_div_cancel₀ _ f.Z_pos.ne']

theorem column_identity (φ : InteriorTest d) (B : Bounds P D) (A : Target d) (x y : ℝ) :
    f.u y * f.action φ x y =
      (φ.columns B A .physical).k (f.t,x,y) * f.flux x .physical y +
      (φ.columns B A .calibrated).k (f.t,x,y) * f.flux x .calibrated y +
      (φ.columns B A .mixed).k (f.t,x,y) * f.flux x .mixed y := by
  rw [f.flux_mix]
  change f.u y * f.action φ x y =
    (d.b (f.t,x,y) * φ.dy.φ (x,y) + d.eta (f.t,x,y)^2/2 * φ.dy.dy.φ (x,y)) * f.u y +
    (d.a (f.t,x)/2 * φ.dx.dx.φ (x,y) + -(d.a (f.t,x)/2) * φ.dx.φ (x,y)) *
      (f.u y * d.weight f.t x f.law y) +
    d.rho (f.t,x,y) * d.eta (f.t,x,y) * sqrt (d.a (f.t,x)) * φ.dx.dy.φ (x,y) *
      (f.u y * sqrt (d.weight f.t x f.law y))
  have ha := A.amin_pos.trans_le (A.bounds _ f.ht x).1
  unfold action variance
  rw [sqrt_mul ha.le]
  ring

def column (x : ℝ) (j : FluxKind) (k : Observable d) (y : ℝ) :=
  k.k (f.t,x,y) * f.flux x j y

theorem column_integrable (B : Bounds P D) (x : ℝ) (j : FluxKind) (k : Observable d) :
    Integrable (f.column x j k) d.factor :=
  ((f.subdensity B x j).test_bound (k.measurable_section _ x) k.nonneg
    (d.ae_factor.mono fun _ hy => k.le _ ⟨f.ht,hy⟩)).1

theorem action_average (φ : InteriorTest d) (B : Bounds P D) (A : Target d) (x : ℝ) :
    Integrable (f.action φ x) f.law ∧
    (∫ y, f.action φ x y ∂f.law) =
      (∫ y, f.column x .physical (φ.columns B A .physical) y ∂d.factor) +
      (∫ y, f.column x .calibrated (φ.columns B A .calibrated) y ∂d.factor) +
       ∫ y, f.column x .mixed (φ.columns B A .mixed) y ∂d.factor := by
  let G (j : FluxKind) := f.column x j (φ.columns B A j)
  have hi (j : FluxKind) : Integrable (G j) d.factor := f.column_integrable B _ _ _
  have hij : Integrable (fun y => G .physical y + G .calibrated y) d.factor :=
    (hi .physical).add (hi .calibrated)
  have he (y : ℝ) : f.u y * f.action φ x y = G .physical y + G .calibrated y + G .mixed y :=
    f.column_identity φ B A x y
  constructor
  · apply f.integrable_of_mul
    simp_rw [he]
    exact hij.add (hi .mixed)
  · rw [f.average]
    simp_rw [he]
    rw [integral_add hij (hi .mixed),integral_add (hi .physical) (hi .calibrated)]

end Fibre

namespace Window
variable {ι : Type*} [Fintype ι] (W : Window P ι) (Q : ℝ → ProbabilityMeasure ℝ)

theorem generator_action (B : Bounds P D) (A : Target d) (φ : ι → InteriorTest d)
    (s : ℝ) (θ : ι → ℝ) (i : ι) :
    let F (x : ℝ) := (W.family s).fibre θ x
    let H (x : ℝ) := ∫ y, (F x).action (φ i) x y ∂(F x).law
    Integrable H (Q s : Measure ℝ) ∧
      W.generator Q (fun j => (φ j).columns B A) s θ i = ∫ x, H x ∂(Q s : Measure ℝ) := by
  intro F H
  let G (j : FluxKind) := W.pairing j ((φ i).columns B A j) s θ
  have he (x : ℝ) : H x = G .physical x + G .calibrated x + G .mixed x :=
    ((F x).action_average (φ i) B A x).2
  have hi (j : FluxKind) : Integrable (G j) (Q s : Measure ℝ) :=
    W.pairing_integrable Q B _ _ _ _
  have hij : Integrable (fun x => G .physical x + G .calibrated x) (Q s : Measure ℝ) :=
    (hi .physical).add (hi .calibrated)
  constructor
  · rw [show H = fun x => _ from funext he]
    exact hij.add (hi .mixed)
  · simp_rw [he]
    rw [integral_add hij (hi .mixed),integral_add (hi .physical) (hi .calibrated)]
    rfl

end Window
end
end LSV.Interval
