/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ControlledLaws
import LSV.SpatialSmoothTestSeparation

/-!
# Smooth interior tests determine a probability on the strip

At fixed time this is only a separation statement. It needs no uniform
bound on derivatives of the cutoffs used to exhaust the interval.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model}

theorem Model.cutoff_on_compact (d : Model) {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ d.I) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ y, f y ∈ Icc 0 1) ∧
      tsupport f ⊆ d.I ∧ ∀ y ∈ K, f y = 1 := by
  let J := insert d.anchor K
  have hc : IsCompact J := hK.insert _
  have hn : J.Nonempty := ⟨_,mem_insert _ _⟩
  have hs : J ⊆ d.I := insert_subset d.anchor_mem hk
  obtain ⟨a,ha⟩ := hc.exists_isLeast hn
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hn
  obtain ⟨l,_,hl,hL⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.isOpen.mem_nhds (hs ha.1))
  obtain ⟨_,r,hr,hR⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.isOpen.mem_nhds (hs hb.1))
  let δ := min ((a-l)/2) ((r-b)/2)
  have he : 0 < δ := lt_min (half_pos (sub_pos.mpr hl.1)) (half_pos (sub_pos.mpr hr.2))
  have hm : a-δ ∈ d.I :=
    hL ⟨by linarith [min_le_left ((a-l)/2) ((r-b)/2),hl.1],by linarith [hl.2]⟩
  have hM : b+δ ∈ d.I :=
    hR ⟨by linarith [hr.1],by linarith [min_le_right ((a-l)/2) ((r-b)/2),hr.2]⟩
  let f : ContDiffBump ((a+b)/2) :=
    ⟨(b-a)/2+δ/2,(b-a)/2+δ,by linarith [ha.2 hb.1],by linarith⟩
  refine ⟨f,f.contDiff,fun _ => ⟨f.nonneg,f.le_one⟩,?_,?_⟩
  · rw [f.tsupport_eq,Real.closedBall_eq_Icc]
    apply Subset.trans _ (d.interval.out hm hM)
    change Icc ((a+b)/2-((b-a)/2+δ)) ((a+b)/2+((b-a)/2+δ)) ⊆ _
    exact Icc_subset_Icc (by linarith) (by linarith)
  · intro y hy
    have hy' : y ∈ J := mem_insert_of_mem _ hy
    apply f.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    change y ∈ Icc ((a+b)/2-((b-a)/2+δ/2)) ((a+b)/2+((b-a)/2+δ/2))
    exact ⟨by linarith [ha.2 hy'],by linarith [hb.2 hy']⟩

theorem Potential.exhaust (P : Potential d) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n y, f n y ∈ Icc 0 1) ∧
      (∀ n, tsupport (f n) ⊆ d.I) ∧ (∀ y ∈ d.I, ∀ᶠ n in atTop, f n y = 1) := by
  choose K hK hs hk using fun n : ℕ => P.proper n
  choose f hf hb hi he using fun n => d.cutoff_on_compact (hK n) (hs n)
  refine ⟨f,hf,hb,hi,fun y hy => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.U (0,y)))]
    with n hn
  exact he n y (hk n 0 ⟨le_rfl,d.T_pos.le⟩ y hy hn)

theorem Potential.laws_eq (P : Potential d) {μ ν : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : d.Lives μ) (hν : d.Lives ν)
    (he : ∀ f : InteriorTest d,
      (∫ z, f.φ z ∂(μ : Measure (ℝ × ℝ))) = ∫ z, f.φ z ∂(ν : Measure (ℝ × ℝ))) : μ = ν := by
  apply spatial_probability_eq_of_smooth_compact_moments
  intro g
  obtain ⟨f,hf,hb,hi,ht⟩ := P.exhaust
  let F (n : ℕ) : InteriorTest d :=
    ⟨⟨fun z => g.1 z * f n z.2,g.2.1.mul ((hf n).comp contDiff_snd),g.2.2.mul_right⟩,
      fun z hz => hi n (tsupport_comp_subset_preimage (f n) continuous_snd
        (tsupport_mul_subset_right hz))⟩
  have h (m : ProbabilityMeasure (ℝ × ℝ)) (hm : d.Lives m) :
      Tendsto (fun n => ∫ z, (F n).φ z ∂(m : Measure (ℝ × ℝ))) atTop
        (𝓝 (∫ z, g.1 z ∂(m : Measure (ℝ × ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g.1 z‖)
      (fun n => (F n).φ.property.1.continuous.aestronglyMeasurable)
      (g.1.integrable _).norm (fun n => ae_of_all _ fun z => ?_) ?_
    · change ‖g.1 z * f n z.2‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (hb n z.2).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb n z.2).2
    · filter_upwards [hm] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht _ hz] with n hn
      change g.1 z = g.1 z * f n z.2
      rw [hn,mul_one]
  exact tendsto_nhds_unique ((h μ hμ).congr' (Eventually.of_forall fun n => he (F n))) (h ν hν)

end
end LSV.Interval
