/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A one-dimensional Sobolev modulus for finite disjoint intervals and
its stability under pointwise limits. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

open AbsolutelyContinuousOnInterval

/-- The sum of increments of a primitive over any disjoint family of
intervals is bounded by the gradient's `Lᵖ` bound times a power of the
total length. -/
theorem sum_dist_primitive_le_sobolev_modulus
    {a b p C : ℝ} (hp : 1 < p) (D f : ℝ → ℝ)
    (hD : MemLp D (ENNReal.ofReal p) (volume.restrict (uIoc a b)))
    (hC : (∫ x in uIoc a b, ‖D x‖ ^ p) ^ (1 / p) ≤ C)
    (hf : ∀ x ∈ uIcc a b, f x = f a + ∫ r in a..x, D r)
    (E : ℕ × (ℕ → ℝ × ℝ)) (hE : E ∈ disjWithin a b) :
    (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) ≤
      C * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / Real.conjExponent p) := by
  obtain ⟨n, I⟩ := E
  let S := fun i => uIoc (I i).1 (I i).2
  let U := ⋃ i ∈ Finset.range n, S i
  have hsub : U ⊆ uIoc a b := biUnion_uIoc_subset_of_mem_disjWithin hE
  have hSm (i : ℕ) : MeasurableSet (S i) := measurableSet_Ioc
  have hUfin : volume U ≠ ∞ := ne_top_of_le_ne_top (by simp [Real.volume_uIoc]) (measure_mono hsub)
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin
  let : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_uIoc])
  have hpair := (mem_ofPred_eq.mp hE).1
  have hd := (mem_ofPred_eq.mp hE).2
  have hD₁ : IntervalIntegrable D volume a b := intervalIntegrable_iff.2
    (hD.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le))
  have hJ (i : ℕ) (hi : i ∈ Finset.range n) : S i ⊆ uIoc a b :=
    uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)
  have hF (i : ℕ) (hi : i ∈ Finset.range n) :
      dist (f (I i).1) (f (I i).2) ≤ ∫ x in S i, ‖D x‖ := by
    rw [Real.dist_eq, hf _ (hpair i hi).1, hf _ (hpair i hi).2, add_sub_add_left_eq_sub]
    have h₁ : IntervalIntegrable D volume a (I i).1 := by
      apply IntervalIntegrable.mono_set' hD₁
      have hx := (hpair i hi).1
      grind [uIoc, uIcc]
    have h₂ : IntervalIntegrable D volume a (I i).2 := by
      apply IntervalIntegrable.mono_set' hD₁
      have hx := (hpair i hi).2
      grind [uIoc, uIcc]
    change |(∫ r in a..(I i).1, D r) - ∫ r in a..(I i).2, D r| ≤ _
    rw [intervalIntegral.integral_interval_sub_left h₁ h₂, intervalIntegral.integral_symm,
      abs_neg, intervalIntegral.abs_intervalIntegral_eq]
    exact abs_integral_le_integral_abs
  have hUreal : volume.real U = ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := by
    have hfin (i : ℕ) (_ : i ∈ Finset.range n) : volume (S i) ≠ ∞ := by simp [S, Real.volume_uIoc]
    rw [measureReal_biUnion_finset (μ := volume) hd (fun i _ => hSm i) hfin]
    apply Finset.sum_congr rfl
    intro i hi
    rw [measureReal_def, show volume (S i) = ENNReal.ofReal |(I i).2 - (I i).1| from Real.volume_uIoc,
      ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq, abs_sub_comm]
  let ν := volume.restrict U
  have hνle : ν ≤ volume.restrict (uIoc a b) := Measure.restrict_mono hsub le_rfl
  have hDu := hD.mono_measure hνle
  have hconj := Real.HolderConjugate.conjExponent hp
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hconj
    (ae_of_all _ (fun x => norm_nonneg (D x))) (ae_of_all _ (fun _ => zero_le_one))
    hDu.norm (memLp_const (1 : ℝ))
  have hEint : IntegrableOn (fun x => ‖D x‖ ^ p) (uIoc a b) := by
    have hh := hD.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)))
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at hh
  have hmono : (∫ x in U, ‖D x‖ ^ p) ≤ ∫ x in uIoc a b, ‖D x‖ ^ p :=
    setIntegral_mono_set hEint (ae_of_all _ (fun x => Real.rpow_nonneg (norm_nonneg _) _))
      (ae_of_all _ hsub)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ x in S i, ‖D x‖ := Finset.sum_le_sum hF
    _ = ∫ x in U, ‖D x‖ := (integral_biUnion_finset _ (fun i _ => hSm i) hd
      (fun i hi => IntegrableOn.mono_set hD₁.def'.norm (hJ i hi))).symm
    _ ≤ (∫ x in U, ‖D x‖ ^ p) ^ (1 / p) * (volume.real U) ^ (1 / Real.conjExponent p) := by
      simpa only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, ν,
        measureReal_restrict_apply_univ] using hh
    _ ≤ _ := by
      rw [hUreal]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg)) _)
      exact (Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (D x)) _))
        hmono (one_div_nonneg.mpr (by linarith : 0 ≤ p))).trans hC

/-- Pointwise limits of primitives with a common spatial `Lᵖ` bound on
their gradients are absolutely continuous on the same interval. -/
theorem absolutelyContinuousOnInterval_of_sobolev_primitive_limit
    {a b p C : ℝ} (hp : 1 < p) (D F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hD : ∀ n, MemLp (D n) (ENNReal.ofReal p) (volume.restrict (uIoc a b)))
    (hC : ∀ n, (∫ x in uIoc a b, ‖D n x‖ ^ p) ^ (1 / p) ≤ C)
    (hF : ∀ n, ∀ x ∈ uIcc a b, F n x = F n a + ∫ r in a..x, D n r)
    (hf : ∀ x ∈ uIcc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    AbsolutelyContinuousOnInterval f a b := by
  have hq := (Real.HolderConjugate.conjExponent hp).symm.one_div_pos
  have hmod (E : ℕ × (ℕ → ℝ × ℝ)) (hE : E ∈ disjWithin a b) :
      (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) ≤
        C * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / Real.conjExponent p) := by
    have hpair := (mem_ofPred_eq.mp hE).1
    have hlim : Tendsto (fun n => ∑ i ∈ Finset.range E.1, dist (F n (E.2 i).1) (F n (E.2 i).2))
        atTop (𝓝 (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2))) := by
      exact tendsto_finsetSum _ (fun i hi => (hf _ (hpair i hi).1).dist (hf _ (hpair i hi).2))
    exact le_of_tendsto_of_tendsto' hlim tendsto_const_nhds
      (fun n => sum_dist_primitive_le_sobolev_modulus hp (D n) (F n) (hD n) (hC n) (hF n) E hE)
  have hcont : ContinuousAt (fun x : ℝ => C * x ^ (1 / Real.conjExponent p)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr hq.le))
  have hcont₀ : Tendsto (fun x : ℝ => C * x ^ (1 / Real.conjExponent p)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne', mul_zero] using hcont.tendsto
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhds_nhds.mp hcont₀ ε hε
  refine ⟨δ, hδ, fun E hE hlen => (hmod E hE).trans_lt ?_⟩
  have hn : 0 ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hh := hsmall (x := ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]; exact hlen)
  exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hh)

/-- An almost-everywhere limit of primitives with a common spatial
`Lᵖ` bound admits an absolutely continuous representative. The same
sequence converges to it at every point of the interval. -/
theorem exists_ac_representative_of_ae_sobolev_primitive_limit
    {a b p C : ℝ} (hab : a < b) (hp : 1 < p) (D F : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hD : ∀ n, MemLp (D n) (ENNReal.ofReal p) (volume.restrict (uIoc a b)))
    (hC : ∀ n, (∫ x in uIoc a b, ‖D n x‖ ^ p) ^ (1 / p) ≤ C)
    (hF : ∀ n, ∀ x ∈ uIcc a b, F n x = F n a + ∫ r in a..x, D n r)
    (hg : ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f a b ∧
      f =ᵐ[volume.restrict (Icc a b)] g ∧
      ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  classical
  have hq := (Real.HolderConjugate.conjExponent hp).symm.one_div_pos
  have hlocal (n : ℕ) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      dist (F n x) (F n y) ≤ C * dist x y ^ (1 / Real.conjExponent p) := by
    have hE : (1, fun _ : ℕ => (x, y)) ∈ disjWithin a b := by
      constructor
      · intro i hi
        simpa only [uIcc_of_le hab.le] using And.intro hx hy
      · intro i hi j hj hij
        have hi₀ : i = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hi)
        have hj₀ : j = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hj)
        exact (hij (hi₀.trans hj₀.symm)).elim
    simpa only [Finset.sum_range_one] using sum_dist_primitive_le_sobolev_modulus hp
      (D n) (F n) (hD n) (hC n) (hF n) _ hE
  have hcont : Tendsto (fun x : ℝ => C * x ^ (1 / Real.conjExponent p)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => C * x ^ (1 / Real.conjExponent p)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr hq.le))
    simpa only [Real.zero_rpow hq.ne', mul_zero] using hc.tendsto
  have hnear {x : ℝ} (hx : x ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ) :
      ∃ y ∈ Icc a b, dist y x < δ ∧ Tendsto (fun n => F n y) atTop (𝓝 (g y)) := by
    have hx' : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hx' δ hδ
    let U := Metric.ball x δ ∩ Ioo a b
    have hUo : IsOpen U := Metric.isOpen_ball.inter isOpen_Ioo
    have hUmem : U.Nonempty := ⟨y, by simpa only [Metric.mem_ball, dist_comm y x] using hyx, hy⟩
    have hUle : U ⊆ Icc a b := fun _ hz => Ioo_subset_Icc_self hz.2
    have hU₀ := hUo.measure_ne_zero volume hUmem
    let : (ae (volume.restrict U)).NeBot := ae_neBot.2 (mt Measure.restrict_eq_zero.mp hU₀)
    have hUae := hg.filter_mono (ae_mono (Measure.restrict_mono hUle le_rfl))
    obtain ⟨z, hz, hzc⟩ := ((ae_restrict_mem hUo.measurableSet).and hUae).exists
    exact ⟨z, hUle hz, hz.1, hzc⟩
  have hlim (x : ℝ) (hx : x ∈ Icc a b) : ∃ v, Tendsto (fun n => F n x) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhds_nhds.mp hcont (ε / 3) (by positivity)
    obtain ⟨y, hy, hyx, hyconv⟩ := hnear hx hδ
    have hdist : ∀ n, dist (F n x) (F n y) < ε / 3 := by
      intro n
      have h := hsmall (x := dist x y) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm x y]
        exact hyx)
      exact (hlocal n hx hy).trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using h))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyconv.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h₁ := dist_triangle (F i x) (F i y) (F j x)
    have h₂ := dist_triangle (F i y) (F j y) (F j x)
    have h₃ := hN i hi j hj
    linarith only [h₁, h₂, h₃, hdist i, hdist j, dist_comm (F j y) (F j x)]
  let f := fun x => if hx : x ∈ Icc a b then (hlim x hx).choose else 0
  have hf (x : ℝ) (hx : x ∈ Icc a b) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [f, dite_eq_left hx] using (hlim x hx).choose_spec
  refine ⟨f, absolutelyContinuousOnInterval_of_sobolev_primitive_limit hp D F f hD hC hF
    (fun x hx => hf x (by simpa only [uIcc_of_le hab.le] using hx)), ?_, hf⟩
  filter_upwards [hg, ae_restrict_mem measurableSet_Icc] with x hx hxmem
  exact tendsto_nhds_unique (hf x hxmem) hx

end LSV
