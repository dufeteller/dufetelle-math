/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PastEvent

/-!
# Time dependent factor tests for the two endpoints of a window

Average the restricted identities over the same kernel centers as in
the deterministic argument. The unrestricted balances supply all the
integrability estimates for the two limits.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}



variable {s t : ℝ} {W : PastEvent d p C s t}
open FactorKernel

namespace FactorTest
variable (J : FactorTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)
  (b : Bump) (a : ℝ)

theorem event_center {W : PastEvent d p C s t} (hw₀ : W.Tests)
    (hs : tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    W.Identity (J.valueTerm f b a) (J.rateTerm p f b a) := by
  let k := fun y => kernel b (y-a)
  have hk : ContDiff ℝ ∞ k := (smooth b).comp (contDiff_id.sub contDiff_const)
  let g := InteriorTest.product f hk hs
  have hw := hw₀ g (u := fun t => J.u (t,a)) (v := fun t => J.ut (t,a))
    (J.value.measurable.comp (measurable_id.prodMk measurable_const))
    (J.time.measurable.comp (measurable_id.prodMk measurable_const)) (J.time.times a)
    (fun s ht => J.dt s ht a)
  have hv : (fun w : Point => J.u (w.1,a) * g.φ w.2) = J.valueTerm f b a := by
    funext w
    exact (mul_assoc _ _ _).symm
  have hr : (fun w : Point => J.ut (w.1,a) * g.φ w.2 + J.u (w.1,a) * g.action p w) =
      J.rateTerm p f b a := by
    funext w
    have he : deriv k = fun y => deriv (kernel b) (y-a) :=
      funext (deriv_comp_sub_const _ _)
    change J.ut (w.1,a) * (k w.2.2 * f w.2) + J.u (w.1,a) *
      (InteriorTest.product f hk hs).action p w = _
    rw [InteriorTest.product_action,he,deriv_comp_sub_const]
    unfold rateTerm kernelWeight k
    ring
  rw [hv,hr] at hw
  exact hw

theorem event_average {W : PastEvent d p C s t} (hw₀ : W.Tests) [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C)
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
  have hi : Integrable (fun w => f w.2) (d.occupation p) := compact_lift f measurable_snd
  obtain ⟨h₁,h₂,h₃⟩ := h.products f
  have hk := (smooth b).continuous
  have hc := FactorKernel.compact b
  have hd := (contDiff_infty_iff_deriv.mp (smooth b)).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  exact (J.weighted_integrable p J.time hk hc hi).fun_add
    (((J.weighted_integrable p J.value hk hc h₁).fun_add
      (J.weighted_integrable p J.value hd.continuous hc.deriv h₂)).fun_add
      (J.weighted_integrable p J.value he.continuous hc.deriv.deriv h₃))

theorem event_smoothed {W : PastEvent d p C s t} (hw₀ : W.Tests) [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C)
    (hs : ∀ a ∈ J.K, tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    W.Identity (fun w => convolved b J.u w * f w.2)
      (J.smoothedRate p f b) := by
  apply (J.event_average p f b hw₀ h hs).congr
  · intro w hw
    unfold valueTerm centers kernelWeight
    rw [integral_mul_const,J.value.averaged b hw]
  exact (d.occupation_domain p).mono fun _ hw => J.rate_average p f b hw.1

end FactorTest
end
end LSV.Interval
