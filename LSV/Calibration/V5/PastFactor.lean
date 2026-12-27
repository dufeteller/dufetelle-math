/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.TestLimit

/-!
# Conditional balance for compact factor profiles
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

theorem event_test {W : PastEvent d.scalarModel p C s t} (hw₀ : EventTests (d := d) W) [IsFiniteMeasure (d.scalarModel.occupation p)] (h : Equation H B μ Q p C) :
    W.Identity (fun w => J.u (Potential.ty w) * f w.2)
      (J.productRate p f) := by
  obtain ⟨B,hb,hs⟩ := LSV.Interval.FactorKernel.sequence J.compact d.isOpen J.inside
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (η : ProbabilityMeasure (ℝ × ℝ)) :=
    J.value.limit_mul J.compact hb (show Integrable (fun z => f z) (η : Measure (ℝ × ℝ))
      from compact_lift f measurable_id) (fun z => (t,z)) (ae_of_all _ fun _ => ht)
  refine (pass_limit p (fun n => J.event_smoothed p f (B n) hw₀ h (hs n))
     (fun n => (J.measurable_rates p f (B n) h).2)
    (fun t ht => he t ht (C t)) ?_).1
  have hi : Integrable (fun w => f w.2) (d.scalarModel.occupation p) := compact_lift f measurable_snd
  obtain ⟨h₁,h₂,h₃⟩ := h.products f
  have hw : ∀ᵐ w ∂d.scalarModel.occupation p, (id w).1 ∈ Icc 0 d.T :=
    (d.scalarModel.occupation_domain p).mono fun _ hz => hz.1
  exact (J.time.limit_mul J.compact hb hi id hw).add
    (((J.value.limit_mul J.compact hb h₁ id hw).add
      (J.first.limit_mul J.compact hb h₂ id hw)).add
        (J.second.limit_mul J.compact hb h₃ id hw))

theorem event_factor {W : PastEvent d.scalarModel p C s t} (hw₀ : EventTests (d := d) W) [IsFiniteMeasure (d.scalarModel.occupation p)]
    (h : Equation H B μ Q p C) :
    W.Identity (fun w => J.u (Potential.ty w)) J.rate ∧
      Integrable J.rate (d.scalarModel.occupation p) := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := LSV.Interval.Exhaustion.exists_columns
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (η : ProbabilityMeasure (ℝ × ℝ)) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun n z => J.u (t,z.2) * G n z)
        (fun z => J.u (t,z.2)) := by
    obtain ⟨M,_,hh⟩ := J.value.bound J.compact
    have hh' : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖J.u (t,z.2)‖ ≤ M :=
      ae_of_all _ fun _ => hh _ ht _
    simpa only [mul_one,id_eq] using (hg.base id).weight hh'
  obtain ⟨k,_⟩ := LSV.Interval.FactorKernel.sequence J.compact d.isOpen J.inside
  refine pass_limit p (fun n => J.event_test p (G n) hw₀ h) (fun n => (J.measurable_rates p (G n)
    (k 0) h).1)
    (fun t ht => he t ht (C t)) ?_
  obtain ⟨hv,hb,hy',hc⟩ := h.coefficients
  have h₀ := J.time.weight J.compact (p := p) (hg.base Prod.snd)
  have h₁ := J.value.weight J.compact ((((hy.product hb).add
    (hyy.product (hy'.div_const 2))).add
      ((hxx.product (hv.div_const 2)).add (hx.product (hv.div_const 2).neg))).add (hxy.product hc))
  have h₂ := J.first.weight J.compact (((hg.product hb).add (hy.product hy')).add (hx.product hc))
  have h₃ := J.second.weight J.compact (hg.product (hy'.div_const 2))
  have hh := h₀.add ((h₁.add h₂).add h₃)
  simp only [mul_zero,mul_one,zero_add,add_zero] at hh
  have hr : J.rate = fun w => J.ut (Potential.ty w) + (J.uy (Potential.ty w) * d.b w +
      J.uyy (Potential.ty w) * (d.eta w^2/2)) := by
    funext w
    unfold rate
    ring
  rw [hr]
  exact hh

end BarrierTest
end
end LSV.Calibration.V5
