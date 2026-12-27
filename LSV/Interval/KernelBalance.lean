/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorProfiles

/-!
# Weighted products with a translated kernel

Each center gives a legal interior test. The product integrability
needed to average the identities holds with the actual coefficients
under the selected occupation measure.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

open FactorKernel

def kernelWeight (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (a : ℝ) (w : Point) :=
  u (w.1,a) * k (w.2.2-a)

namespace FactorTest
variable (J : FactorTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)
  (b : Bump) (a : ℝ)

def valueTerm (a : ℝ) (w : Point) := kernelWeight J.u (kernel b) a w * f w.2

def rateTerm (a : ℝ) (w : Point) :=
  kernelWeight J.ut (kernel b) a w * f w.2 +
    (kernelWeight J.u (kernel b) a w * d.planar p f w +
      kernelWeight J.u (deriv (kernel b)) a w * d.transport p f w +
      kernelWeight J.u (deriv (deriv (kernel b))) a w * d.curvature f w)

theorem per_center [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C)
    (hs : tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    Balance d μ C (d.occupation p) (J.valueTerm f b a) (J.rateTerm p f b a) := by
  let k := fun y => kernel b (y-a)
  have hk : ContDiff ℝ ∞ k := (smooth b).comp (contDiff_id.sub contDiff_const)
  let g := InteriorTest.product f hk hs
  have hw := h.weighted g (u := fun t => J.u (t,a)) (v := fun t => J.ut (t,a))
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

def centers := (volume : Measure ℝ).restrict J.K

instance : IsFiniteMeasure J.centers := by
  unfold centers
  exact isFiniteMeasure_restrict.mpr J.compact.measure_lt_top.ne

theorem endpoints (t : ℝ) (ht : t ∈ Icc 0 d.T) (ν : ProbabilityMeasure (ℝ × ℝ)) :
    Integrable (fun z => J.valueTerm f b z.1 (t,z.2)) (J.centers.prod (ν : Measure (ℝ × ℝ))) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => J.u (t,z.1) * kernel b (z.2.2-z.1)) :=
    ((J.value.space ht).comp continuous_fst).mul
      ((smooth b).continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_fst))
  obtain ⟨M,hpos,hM⟩ := J.value.bound J.compact
  obtain ⟨N,hN⟩ := (FactorKernel.compact b).exists_bound_of_continuous (smooth b).continuous
  have hfi : Integrable (fun z => f z) (ν : Measure (ℝ × ℝ)) := compact_lift f measurable_id
  apply (hfi.comp_snd J.centers).bdd_mul hc.aestronglyMeasurable (c := M*N)
  refine ae_of_all _ fun z => ?_
  rw [norm_mul]
  exact mul_le_mul (hM _ ht _) (hN _) (norm_nonneg _) hpos

theorem weighted_integrable [IsFiniteMeasure (d.occupation p)] {u : ℝ × ℝ → ℝ} (hu : Profile d J.K u)
    {k : ℝ → ℝ} (hk : Continuous k) (hs : HasCompactSupport k) {F : Point → ℝ}
    (hi : Integrable F (d.occupation p)) :
    Integrable (fun z => kernelWeight u k z.1 z.2 * F z.2)
      (J.centers.prod (d.occupation p)) := by
  have hm : Measurable (fun z : ℝ × Point => kernelWeight u k z.1 z.2) :=
    (hu.measurable.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (hk.measurable.comp (((measurable_snd.comp measurable_snd).comp measurable_snd).sub
        measurable_fst))
  obtain ⟨M,hM,h₁⟩ := hu.bound J.compact
  obtain ⟨N,h₂⟩ := hs.exists_bound_of_continuous hk
  apply (hi.comp_snd J.centers).bdd_mul hm.aestronglyMeasurable (c := M*N)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (d.occupation_domain p)] with z hz
  rw [kernelWeight,norm_mul]
  exact mul_le_mul (h₁ _ hz.1 _) (h₂ _) (norm_nonneg _) hM

theorem averaged_balance [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C)
    (hs : ∀ a ∈ J.K, tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    Balance d μ C (d.occupation p)
      (fun w => ∫ a, J.valueTerm f b a w ∂J.centers)
      (fun w => ∫ a, J.rateTerm p f b a w ∂J.centers) := by
  have hh : ∀ᵐ a ∂J.centers, Balance d μ C (d.occupation p)
      (J.valueTerm f b a) (J.rateTerm p f b a) :=
    (ae_restrict_mem J.compact.measurableSet).mono fun a ha =>
      J.per_center p f b a h (hs a ha)
  refine Balance.average hh (J.endpoints f b 0 ⟨le_rfl,d.T_pos.le⟩ μ)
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

end FactorTest
end
end LSV.Interval
