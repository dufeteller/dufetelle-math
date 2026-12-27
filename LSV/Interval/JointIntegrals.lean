/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FiniteDensity
import LSV.ContinuousDensityProbability

/-!
# Disintegration identities for the actual finite approximations

The two iterated integrals in the moment system equal the integral
against the joint density. For nonnegative observables, integrability
can be checked by the conditional means alone once each fibre integral
is finite.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable {Q : ℝ → ProbabilityMeasure ℝ}

namespace Window
variable (W : Window P ι) (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ)
  {t : ℝ} (ht : t ∈ Icc W.τ d.T)

include ht in
theorem fibre_average (g : ℝ × ℝ → ℝ) (x : ℝ) :
    (∫ y, Model.slice (W.joint q θ) t (x,y) * g (x,y) ∂d.factor) =
      q.q (t,x) * ∫ y, g (x,y) ∂(W.state θ (t,x)).law := by
  simp only [Model.slice,joint,ht,ite_true,mul_assoc,integral_const_mul,Fibre.average]

include ht in
theorem joint_average (g : ℝ × ℝ → ℝ)
    (hi : Integrable (fun z => Model.slice (W.joint q θ) t z * g z) d.plane) :
    (∫ z, Model.slice (W.joint q θ) t z * g z ∂d.plane) =
      ∫ x, ∫ y, g (x,y) ∂(W.state θ (t,x)).law ∂(Q t : Measure ℝ) := by
  rw [integral_prod _ hi, ← q.law t (W.live ht),
    integral_withDensity_ofReal _ _ (q.continuous _ (W.live ht)).measurable.aemeasurable
      (ae_of_all _ fun x => (q.positive _ (W.live ht) x).le)]
  exact integral_congr_ae (ae_of_all _ (W.fibre_average q θ ht g))

include ht in
theorem joint_integrable_of_nonneg (hc : Continuous θ) (g : ℝ × ℝ → ℝ)
    (hm : Measurable g) (hp : ∀ x, ∀ y ∈ d.I, 0 ≤ g (x,y))
    (hf : ∀ x, Integrable (fun y => g (x,y)) (W.state θ (t,x)).law)
    (ha : Integrable (fun x => ∫ y, g (x,y) ∂(W.state θ (t,x)).law) (Q t : Measure ℝ)) :
    Integrable (fun z => Model.slice (W.joint q θ) t z * g z) d.plane := by
  have hm' : Measurable (Model.slice (W.joint q θ) t) :=
    (W.joint_measurable q θ hc).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  apply (integrable_prod_iff (hm'.mul hm).aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro x
    change Integrable (fun y => Model.slice (W.joint q θ) t (x,y) * g (x,y)) d.factor
    simp only [Model.slice,joint,ht,ite_true,mul_assoc]
    exact ((W.state θ (t,x)).integrable_mul (hf x)).const_mul _
  · rw [← q.law _ (W.live ht)] at ha
    have hh := (integrable_withDensity_iff_integrable_smul'
      (q.continuous t (W.live ht)).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp ha
    refine hh.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (q.positive _ (W.live ht) x).le]
    refine (W.fibre_average q θ ht g x).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [d.ae_factor] with y hy
    exact (Real.norm_of_nonneg (mul_nonneg (W.joint_nonneg q θ ((t,x),y)) (hp x y hy))).symm

include ht in
theorem joint_test (hc : Continuous θ) (i : ι) :
    (∫ z, Model.slice (W.joint q θ) t z * W.test i z ∂d.plane) =
      (W.family t).raw (Q t) (θ t) i := by
  have hi := (W.joint_slice q θ hc ht).1.mul_bdd
    (W.test i).continuous.aestronglyMeasurable (ae_of_all _ (W.test i).norm_coe_le_norm)
  exact W.joint_average q θ ht (W.test i) hi

end Window
end
end LSV.Interval
