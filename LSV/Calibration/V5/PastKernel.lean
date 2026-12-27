/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ProductAction

/-!
# Averaging products over translates of the factor mollifier
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

open LSV.Interval (Profile kernelWeight convolved DominatedLimit)
open LSV.Interval.FactorKernel
variable {s t : ℝ} {W : PastEvent d.scalarModel p C s t}

namespace BarrierTest
variable (J : BarrierTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)
  (b : Bump) (a : ℝ)

def rateTerm (a : ℝ) (w : Point) :=
  kernelWeight J.ut (kernel b) a w * f w.2 +
    (kernelWeight J.u (kernel b) a w * d.action p f w +
      kernelWeight J.u (deriv (kernel b)) a w * d.transport p f w +
      kernelWeight J.u (deriv (deriv (kernel b))) a w * d.curvature f w)

def smoothedRate (w : Point) :=
  convolved b J.ut w * f w.2 + (convolved b J.u w * d.action p f w +
    convolved b J.uy w * d.transport p f w + convolved b J.uyy w * d.curvature f w)

theorem rate_average {w : Point} (ht : w.1 ∈ Icc 0 d.T) :
    (∫ a, J.rateTerm p f b a w ∂J.centers) = J.smoothedRate p f b w := by
  have aux {u : ℝ × ℝ → ℝ} (hu : Profile d.scalarModel J.K u) {k : ℝ → ℝ}
      (hk : Continuous k) (v : ℝ) :
      Integrable (fun a => kernelWeight u k a w * v) J.centers :=
    (((hu.space ht).mul (hk.comp (continuous_const.sub continuous_id))).mul
      continuous_const).continuousOn.integrableOn_compact J.compact
  have hk := (smooth b).continuous
  have hd := (contDiff_infty_iff_deriv.mp (smooth b)).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have h₁ := aux J.time hk (f w.2)
  have h₂ := aux J.value hk (d.action p f w)
  have h₃ := aux J.value hd.continuous (d.transport p f w)
  have h₄ := aux J.value he.continuous (d.curvature f w)
  obtain ⟨hy,hyy⟩ := transfer b (J.value.space ht) (J.first.space ht) (J.second.space ht)
    (J.value.support J.compact ht) (J.first.support J.compact ht) (J.second.support J.compact ht)
    (J.dy _ ht) (J.dyy _ ht) (J.value.outside _ ht) w.2.2
  unfold rateTerm
  rw [integral_add h₁ ((h₂.fun_add h₃).fun_add h₄),integral_add (h₂.fun_add h₃) h₄,
    integral_add h₂ h₃,integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const]
  unfold kernelWeight LSV.Interval.FactorTest.centers
  rw [J.time.averaged b ht,J.value.averaged b ht,hy,hyy]
  rfl

theorem event_center {W : PastEvent d.scalarModel p C s t} (hw₀ : EventTests (d := d) W)
    (hs : tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    W.Identity (J.valueTerm f b a) (J.rateTerm p f b a) := by
  let k := fun y => kernel b (y-a)
  have hk : ContDiff ℝ ∞ k := (smooth b).comp (contDiff_id.sub contDiff_const)
  let g := LSV.Interval.InteriorTest.product (d := d.scalarModel) f hk hs
  have hw := hw₀ g.φ (u := fun t => J.u (t,a)) (v := fun t => J.ut (t,a))
    (J.value.measurable.comp (measurable_id.prodMk measurable_const))
    (J.time.measurable.comp (measurable_id.prodMk measurable_const)) (J.time.times a)
    (fun s ht => J.dt s ht a)
  have hv : (fun w : Point => J.u (w.1,a) * g.φ w.2) = J.valueTerm f b a := by
    funext w
    exact (mul_assoc _ _ _).symm
  have hr : (fun w : Point => J.ut (w.1,a) * g.φ w.2 + J.u (w.1,a) * d.action p g.φ w) =
      J.rateTerm p f b a := by
    funext w
    have he : deriv k = fun y => deriv (kernel b) (y-a) :=
      funext (deriv_comp_sub_const _ _)
    change J.ut (w.1,a) * (k w.2.2 * f w.2) + J.u (w.1,a) *
      d.action p (LSV.Interval.InteriorTest.product (d := d.scalarModel) f hk hs).φ w = _
    rw [product_action,he,deriv_comp_sub_const]
    unfold rateTerm kernelWeight k
    ring
  rw [hv,hr] at hw
  exact hw

theorem event_average {W : PastEvent d.scalarModel p C s t} (hw₀ : EventTests (d := d) W) [IsFiniteMeasure (d.scalarModel.occupation p)]
    (h : Equation H B μ Q p C)
    (hs : ∀ a ∈ J.K, tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    W.Identity
      (fun w => ∫ a, J.valueTerm f b a w ∂J.centers)
      (fun w => ∫ a, J.rateTerm p f b a w ∂J.centers) := by
  have hh : ∀ᵐ a ∂J.centers, W.Identity
      (J.valueTerm f b a) (J.rateTerm p f b a) :=
    (ae_restrict_mem J.compact.measurableSet).mono fun a ha =>
      J.event_center p f b a hw₀ (hs a ha)
  refine PastEvent.average hh
    (fun t ht => J.endpoints f b t ht (C t)) ?_
  have hi : Integrable (fun w => f w.2) (d.scalarModel.occupation p) := compact_lift f measurable_snd
  obtain ⟨h₁,h₂,h₃⟩ := h.products f
  have hk := (smooth b).continuous
  have hc := LSV.Interval.FactorKernel.compact b
  have hd := (contDiff_infty_iff_deriv.mp (smooth b)).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  exact (J.weighted_integrable p J.time hk hc hi).fun_add
    (((J.weighted_integrable p J.value hk hc h₁).fun_add
      (J.weighted_integrable p J.value hd.continuous hc.deriv h₂)).fun_add
      (J.weighted_integrable p J.value he.continuous hc.deriv.deriv h₃))

theorem event_smoothed {W : PastEvent d.scalarModel p C s t} (hw₀ : EventTests (d := d) W) [IsFiniteMeasure (d.scalarModel.occupation p)]
    (h : Equation H B μ Q p C)
    (hs : ∀ a ∈ J.K, tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    W.Identity (fun w => convolved b J.u w * f w.2)
      (J.smoothedRate p f b) := by
  apply (J.event_average p f b hw₀ h hs).congr
  · intro w hw
    unfold LSV.Interval.FactorTest.valueTerm LSV.Interval.FactorTest.centers kernelWeight
    rw [integral_mul_const,J.value.averaged b hw]
  exact (d.scalarModel.occupation_domain p).mono fun _ hw => J.rate_average p f b hw.1

end BarrierTest
end
end LSV.Calibration.V5
