/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PastEventKernel

/-!
# The factor identity under an arbitrary past event
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}



variable {s t : ℝ}
open FactorKernel
namespace FactorTest
variable (J : FactorTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)

theorem event_test {W : PastEvent d p C s t} (hw₀ : W.Tests) [IsFiniteMeasure (d.occupation p)] (h : InteriorEquation P μ Q p C) :
    W.Identity (fun w => J.u (Potential.ty w) * f w.2)
      (J.rate p f) := by
  obtain ⟨B,hb,hs⟩ := FactorKernel.sequence J.compact d.isOpen J.inside
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (η : ProbabilityMeasure (ℝ × ℝ)) :=
    J.value.limit_mul J.compact hb (show Integrable (fun z => f z) (η : Measure (ℝ × ℝ))
      from compact_lift f measurable_id) (fun z => (t,z)) (ae_of_all _ fun _ => ht)
  refine PastEvent.limit (fun n => J.event_smoothed p f (B n) hw₀ h (hs n))
     (fun n => J.smoothed_balance p f (B n) h (hs n))
    (fun t ht => he t ht (C t)) ?_
  have hi : Integrable (fun w => f w.2) (d.occupation p) := compact_lift f measurable_snd
  obtain ⟨h₁,h₂,h₃⟩ := h.products f
  have hw : ∀ᵐ w ∂d.occupation p, (id w).1 ∈ Icc 0 d.T :=
    (d.occupation_domain p).mono fun _ hz => hz.1
  exact (J.time.limit_mul J.compact hb hi id hw).add
    (((J.value.limit_mul J.compact hb h₁ id hw).add
      (J.first.limit_mul J.compact hb h₂ id hw)).add
        (J.second.limit_mul J.compact hb h₃ id hw))

theorem event_factor {W : PastEvent d p C s t} (hw₀ : W.Tests) [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C) :
    W.Identity (fun w => J.u (Potential.ty w)) J.factorRate := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := Exhaustion.exists_columns
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (η : ProbabilityMeasure (ℝ × ℝ)) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun n z => J.u (t,z.2) * G n z)
        (fun z => J.u (t,z.2)) := by
    obtain ⟨M,_,hh⟩ := J.value.bound J.compact
    have hh' : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖J.u (t,z.2)‖ ≤ M :=
      ae_of_all _ fun _ => hh _ ht _
    simpa only [mul_one,id_eq] using (hg.base id).weight hh'
  refine PastEvent.limit (fun n => J.event_test p (G n) hw₀ h) (fun n => J.test p (G n) h)
    (fun t ht => he t ht (C t)) ?_
  obtain ⟨hv,hb,hy',hc⟩ := h.coefficients
  have h₀ := J.time.weight J.compact (p := p) (hg.base Prod.snd)
  have h₁ := J.value.weight J.compact ((((hy.product hb).add
    (hyy.product (hy'.div_const 2))).add
      ((hxx.product (hv.div_const 2)).sub (hx.product (hv.div_const 2)))).add (hxy.product hc))
  have h₂ := J.first.weight J.compact (((hg.product hb).add (hy.product hy')).add (hx.product hc))
  have h₃ := J.second.weight J.compact (hg.product (hy'.div_const 2))
  have hh := h₀.add ((h₁.add h₂).add h₃)
  simp only [mul_zero,mul_one,zero_add,add_zero,sub_zero] at hh
  exact hh

end FactorTest
end
end LSV.Interval
