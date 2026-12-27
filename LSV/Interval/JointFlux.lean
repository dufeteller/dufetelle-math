/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointIntegrals
import LSV.Interval.FiniteExistence

/-!
# The finite system and the limit use the same normalized flux

The price-dependent factor cancels inside the conditional quotient.
After disintegration the three columns of the generator are the ordinary
density, its calibrated density and their geometric mean. They are
tested against bounded Borel functions on the physical cylinder.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {ι : Type*} [Fintype ι] {Q : ℝ → ProbabilityMeasure ℝ}

def Model.current (d : Model) (p : Cylinder → ℝ) : FluxKind → Cylinder → ℝ
  | .physical => p
  | .calibrated => d.calibrated p
  | .mixed => fun z => sqrt (p z) * sqrt (d.calibrated p z)

def Observable.integrated (k : Observable d) (p : Cylinder → ℝ) (j : FluxKind) (t : ℝ) :=
  ∫ x, ∫ y, k.k (t,x,y) * d.current p j ((t,x),y) ∂d.factor

def InteriorTest.rate (f : InteriorTest d) (B : Bounds P D) (A : Target d)
    (p : Cylinder → ℝ) (t : ℝ) :=
  (f.columns B A .physical).integrated p .physical t +
  (f.columns B A .calibrated).integrated p .calibrated t +
  (f.columns B A .mixed).integrated p .mixed t

namespace Window
variable (W : Window P ι) (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ)
  {t : ℝ} (ht : t ∈ Icc W.τ d.T)

include ht in
theorem joint_quotient (x : ℝ) :
    Calibration.conditionalMoment (ν := d.factor) (W.joint q θ) (d.V ∘ point)
      (d.marginal (W.joint q θ)) (t,x) = d.mean t x (W.state θ (t,x)).law := by
  rw [Calibration.conditionalMoment,W.joint_marginal q θ ht,Calibration.moment,Model.mean,
    Fibre.average]
  have he (y : ℝ) : (d.V ∘ point) ((t,x),y) * W.joint q θ ((t,x),y) =
      q.q (t,x) * ((W.state θ (t,x)).u y * d.fibre t x y) := by
    simp only [Function.comp_apply,point,joint,ht,ite_true,Model.fibre]
    ring
  simp_rw [he]
  rw [integral_const_mul,mul_div_cancel_left₀ _ (q.positive _ (W.live ht) _).ne']

include ht in
theorem joint_tilt (x y : ℝ) :
    d.calibrated (W.joint q θ) ((t,x),y) = q.q (t,x) * (W.state θ (t,x)).v x y := by
  have he : (W.state θ (t,x)).t = t := W.time_eq ht
  rw [Model.calibrated,Calibration.flux,W.joint_quotient q θ ht,Fibre.v,Model.weight,he]
  simp only [Function.comp_apply,point,joint,ht,ite_true,Model.fibre]
  ring

include ht in
theorem joint_current (j : FluxKind) (x y : ℝ) :
    d.current (W.joint q θ) j ((t,x),y) =
      q.q (t,x) * (W.state θ (t,x)).flux x j y := by
  have hu : W.joint q θ ((t,x),y) = q.q (t,x) * (W.state θ (t,x)).u y := by simp [joint,ht]
  cases j with
  | physical => exact hu
  | calibrated => exact W.joint_tilt q θ ht x y
  | mixed =>
    simp only [Model.current,Fibre.flux,geometric]
    rw [← sqrt_mul (W.joint_nonneg _ _ _),hu,W.joint_tilt q θ ht]
    rw [mul_mul_mul_comm,← sq,sqrt_mul (sq_nonneg _),sqrt_sq (q.positive _ (W.live ht) x).le]

include ht in
theorem integrated_field (j : FluxKind) (k : Observable d) :
    k.integrated (W.joint q θ) j t = W.field Q j k t (θ t) := by
  rw [Observable.integrated,field,← q.law t (W.live ht),
    integral_withDensity_ofReal _ _ (q.continuous _ (W.live ht)).measurable.aemeasurable
      (ae_of_all _ fun x => (q.positive _ (W.live ht) x).le)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [pairing, W.time_eq ht, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [W.joint_current q θ ht, mul_left_comm]
  rfl

include ht in
theorem rate_eq_rhs (B : Bounds P D) (A : Target d) (φ : ι → InteriorTest d) (i : ι) :
    (φ i).rate B A (W.joint q θ) t = W.rhs Q φ t (θ t) i := by
  rw [← W.generator_eq_rhs Q B A φ,InteriorTest.rate]
  simp only [W.integrated_field q θ ht,generator]

theorem off_current (hs : t ∉ Icc W.τ d.T) (j : FluxKind) (x y : ℝ) :
    d.current (W.joint q θ) j ((t,x),y) = 0 := by
  have hz : W.joint q θ ((t,x),y) = 0 := by simp [joint,hs]
  cases j <;> simp [Model.current,Model.calibrated,Calibration.flux,hz]

theorem off_rate (hs : t ∉ Icc W.τ d.T) (B : Bounds P D) (A : Target d) (f : InteriorTest d) :
    f.rate B A (W.joint q θ) t = 0 := by
  simp [InteriorTest.rate,Observable.integrated,W.off_current q θ hs]

end Window
end
end LSV.Interval
