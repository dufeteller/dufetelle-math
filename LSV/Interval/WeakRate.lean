/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointFlux

/-!
# Uniform convergence of integrated generator tests

Taking a time primitive and integrating away the two state coordinates
costs at most the L¹ distance on the cylinder, uniformly in maturity.
Multiplication by any generator column is bounded on this cylinder.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

def Model.total (d : Model) (p : Cylinder → ℝ) (s : ℝ) :=
  ∫ x, ∫ y, p ((s,x),y) ∂d.factor

theorem Model.total_integrable (d : Model) (hi : Integrable p d.cylinder) :
    IntegrableOn (d.total p) (Icc 0 d.T) := by
  unfold Model.cylinder at hi
  rw [d.base_eq] at hi
  exact hi.integral_prod_left.integral_prod_left

theorem Model.total_integral (d : Model) (hi : Integrable p d.cylinder)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (∫ s in Ioc 0 t, d.total p s) =
      ∫ z in {z : Cylinder | z.1.1 ∈ Ioc 0 t}, p z ∂d.cylinder := by
  let S := {z : Cylinder | z.1.1 ∈ Ioc 0 t}
  have hm : MeasurableSet S := (measurable_fst.comp measurable_fst) measurableSet_Ioc
  have hh : Integrable (S.indicator p) d.cylinder := hi.indicator hm
  have hs : Ioc 0 t ⊆ Icc 0 d.T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  rw [← integral_indicator hm,integral_prod _ hh]
  have hi' := hh.integral_prod_left
  rw [d.base_eq] at hi' ⊢
  rw [integral_prod _ hi']
  have he (s : ℝ) : (∫ x, ∫ y, S.indicator p ((s,x),y) ∂d.factor) =
      (Ioc 0 t).indicator (d.total p) s := by
    by_cases h : s ∈ Ioc 0 t <;> simp only [indicator,S,Set.mem_ofPred_eq,h,ite_true,ite_false,
      integral_zero,total]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,Model.clock,Measure.restrict_restrict_of_subset hs]

theorem Strong.primitive (H : Strong d.cylinder pn p) :
    TendstoUniformlyOn (fun n t => ∫ s in Ioc 0 t, d.total (pn n) s)
      (fun t => ∫ s in Ioc 0 t, d.total p s) atTop (Icc 0 d.T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [H.2.2.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  rw [d.total_integral H.1 ht,d.total_integral (H.2.1 n) ht,dist_comm,dist_eq_norm,
    ← integral_sub (H.2.1 n).integrableOn H.1.integrableOn]
  refine (norm_integral_le_integral_norm _).trans_lt (lt_of_le_of_lt ?_ hn)
  simp only [Real.norm_eq_abs]
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => abs_nonneg _)
    ((H.2.1 n).sub H.1).abs

theorem DensityLimit.currents (H : DensityLimit P pn p) (B : Bounds P D) (j : FluxKind) :
    Strong d.cylinder (fun n => d.current (pn n) j) (d.current p j) := by
  obtain ⟨hc,_,h₀,hn,_⟩ := H.calibrated B
  cases j with
  | physical => exact H.strong
  | calibrated => exact hc
  | mixed =>
    exact LSV.sqrt_product_L1_tendsto pn (fun n => d.calibrated (pn n)) p (d.calibrated p)
      H.strong.2.1 hc.2.1 H.strong.1 hc.1 H.positive hn H.limit_nonnegative h₀
      H.strong.2.2 hc.2.2

theorem DensityLimit.column (H : DensityLimit P pn p) (B : Bounds P D)
    (k : Observable d) (j : FluxKind) :
    IntegrableOn (k.integrated p j) (Icc 0 d.T) ∧
    (∀ n, IntegrableOn (k.integrated (pn n) j) (Icc 0 d.T)) ∧
    TendstoUniformlyOn (fun n t => ∫ s in Ioc 0 t, k.integrated (pn n) j s)
      (fun t => ∫ s in Ioc 0 t, k.integrated p j s) atTop (Icc 0 d.T) := by
  have hc := (H.currents B j).bounded (k.k ∘ point) (k.measurable.comp measurable_point)
    (K := k.bound) (d.ae_domain.mono fun z hz => k.le _ hz)
  exact ⟨d.total_integrable hc.1,fun n => d.total_integrable (hc.2.1 n),hc.primitive⟩

private theorem three_integrals {T t : ℝ} (ht : t ∈ Icc 0 T)
    {f g h : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (hh : IntegrableOn h (Icc 0 T)) :
    (∫ s in Ioc 0 t, f s) + (∫ s in Ioc 0 t, g s) + (∫ s in Ioc 0 t, h s) =
      ∫ s in Ioc 0 t, f s + g s + h s := by
  have hs : Ioc 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  rw [← integral_add (hf.mono_set hs) (hg.mono_set hs)]
  exact (integral_add ((hf.mono_set hs).add (hg.mono_set hs)) (hh.mono_set hs)).symm

theorem DensityLimit.rates (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (f : InteriorTest d) :
    IntegrableOn (f.rate B A p) (Icc 0 d.T) ∧
    (∀ n, IntegrableOn (f.rate B A (pn n)) (Icc 0 d.T)) ∧
    TendstoUniformlyOn (fun n t => ∫ s in Ioc 0 t, f.rate B A (pn n) s)
      (fun t => ∫ s in Ioc 0 t, f.rate B A p s) atTop (Icc 0 d.T) := by
  obtain ⟨hf,hfn,hf'⟩ := H.column B (f.columns B A .physical) .physical
  obtain ⟨hg,hgn,hg'⟩ := H.column B (f.columns B A .calibrated) .calibrated
  obtain ⟨hh,hhn,hh'⟩ := H.column B (f.columns B A .mixed) .mixed
  refine ⟨(hf.add hg).add hh,fun n => ((hfn n).add (hgn n)).add (hhn n),?_⟩
  refine (((hf'.add hg').add hh').congr_right ?_).congr ?_
  · exact fun _ ht => three_integrals ht hf hg hh
  · exact Eventually.of_forall fun n _ ht => three_integrals ht (hfn n) (hgn n) (hhn n)

end
end LSV.Interval
