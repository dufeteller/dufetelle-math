/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Increments

/-!
# One subsequence for all dates, with the original initial law and prescribed prices
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open V5

theorem moment_modulus (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ D.T →
      dist (Tests.value (φ j) (F.law n t)) (Tests.value (φ j) (F.law n s)) ≤ K*(t-s) + ε := by
  let K := |Stage.envelope P D (φ j)|+1
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [eventually_ge_atTop j,F.error_tends.eventually
    (gt_mem_nhds (half_pos hε))] with n hn he
  intro s t hs hst ht
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hn⟩
  have hu : Ioc s t ⊆ Ioc (0:ℝ) D.T := Ioc_subset_Ioc hs ht
  have hx : |F.u n t i - F.u n s i| ≤ K*(t-s) := by
    rw [F.increment n i hs hst ht]
    have hb : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖F.velocity n i r‖ ≤ K :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr => (F.velocity_bound n i (hu hr)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have hh := norm_integral_le_of_norm_le_const hb
    rwa [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hst)] at hh
  have h₁ := F.balance n i (show s ∈ Icc 0 D.T from ⟨hs,hst.trans ht⟩)
  have h₂ := F.balance n i (show t ∈ Icc 0 D.T from ⟨hs.trans hst,ht⟩)
  change |Tests.value (φ j) (F.law n s) - F.u n s i| ≤ _ at h₁
  change |Tests.value (φ j) (F.law n t) - F.u n t i| ≤ _ at h₂
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [he,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem extract (hφ : Tests.Core φ) {K : Set (ProbabilityMeasure (ℝ × ℝ))}
    (hK : IsCompact K) (hu : ∀ n t, F.law n t ∈ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t : ℝ, ∃ ν ∈ K,
      Tendsto (fun n => F.law (σ n) t) atTop (𝓝 ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (n : ℕ) (s : ℚ) : K := ⟨F.law n s,hu n s⟩
  obtain ⟨v,σ,hσ,hv⟩ := CompactSpace.tendsto_subseq U
  refine ⟨σ,hσ,fun t => ?_⟩
  by_cases ht : t ∈ Ioc 0 D.T
  case neg =>
    refine ⟨μ,by simpa only [F.law_zero] using hu 0 0,?_⟩
    simp only [law,dite_eq_right ht]
    exact tendsto_const_nhds
  apply hφ.converges hK (fun n => hu (σ n) t)
  intro i
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk₀,he⟩ := F.moment_modulus i (show 0 < ε/8 by positivity)
  let δ := (ε/8)/k
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,hst⟩ := exists_rat_btwn (max_lt ht.1 (sub_lt_self t hd))
  obtain ⟨hs₀,hs'⟩ := max_lt_iff.mp hs
  have hk : k * (t-s) < ε/8 := (lt_div_iff₀' hk₀).mp (show t-s < δ by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually he)
  let W (t : ℝ) (n : ℕ) := Tests.value (φ i) (F.law (σ n) t)
  have hv' : Tendsto (W s) atTop (𝓝 (Tests.value (φ i) (v s).val)) :=
    ((Tests.continuous_value (φ i)).comp continuous_subtype_val).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp hv s)
  obtain ⟨M,hM'⟩ := Metric.cauchySeq_iff.mp hv'.cauchySeq (ε/2) (by positivity)
  have hn (n : ℕ) (h : N ≤ n) : dist (W t n) (W s n) < ε/4 := by
    exact (hN n h s t hs₀.le hst.le ht.2).trans_lt (by linarith)
  refine ⟨max N M,fun m hm n hn' => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  calc
    _ ≤ dist (W t m) (W s m) + dist (W s m) (W t n) := dist_triangle _ _ _
    _ ≤ dist (W t m) (W s m) + (dist (W s m) (W s n) + dist (W s n) (W t n)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by rw [dist_comm (W s n)]; linarith [hn m hm₁,hn n hn₁,hM' m hm₂ n hn₂]


/-- A continuous limit curve with the right initial law and all the price marginals.
The same extraction works for all dates, including time zero. -/
theorem narrow_limit (hφ : Tests.Core φ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ν : ℝ → ProbabilityMeasure (ℝ × ℝ),
      ContinuousOn ν (Icc 0 D.T) ∧ ν 0 = μ ∧ (∀ t, ∀ᵐ z ∂(ν t : Measure (ℝ × ℝ)), 0 ≤ z.2) ∧
      (∀ t ∈ Icc 0 D.T, (ν t).map Prod.fst = F.Z.Q t) ∧
      ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t)) := by
  obtain ⟨K,hK,hl,hu⟩ := F.compact_laws
  obtain ⟨σ,hσ,h⟩ := F.extract hφ hK hu
  choose ν hν hv using h
  refine ⟨σ,hσ,ν,?_,?_,fun t => hl _ (hν t),?_,hv⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let G (u : K) (i : ℕ) := Tests.value (φ i) u.val
    have hc : Continuous G :=
      continuous_pi fun i => (Tests.continuous_value (φ i)).comp continuous_subtype_val
    have he := hc.isClosedEmbedding (fun u v h => Subtype.ext (hφ.separates (congrFun h)))
    let f (s : ℝ) : K := ⟨ν s,hν s⟩
    suffices ContinuousOn f (Icc 0 D.T) from continuous_subtype_val.comp_continuousOn this
    apply he.isInducing.continuousOn_iff.mpr
    apply continuousOn_pi.mpr
    intro i
    apply Metric.continuousOn_iff.mpr
    intro s hs ε hε
    obtain ⟨k,hk,hb⟩ := F.moment_modulus i (half_pos hε)
    refine ⟨ε/2/k,by positivity,fun t ht hts => ?_⟩
    have hx (a : ℝ) := (Tests.continuous_value (φ i)).continuousAt.tendsto.comp (hv a)
    have hd : dist (Tests.value (φ i) (ν t)) (Tests.value (φ i) (ν s)) ≤ k*dist t s + ε/2 := by
      apply le_of_tendsto ((hx t).dist (hx s))
      filter_upwards [hσ.tendsto_atTop.eventually hb] with n hn
      dsimp only [Function.comp_apply]
      rcases le_total s t with hst | hst
      · rw [Real.dist_eq t s,abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hn s t hs.1 hst ht.2
      rw [dist_comm,dist_comm t s,Real.dist_eq s t,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hn t s ht.1 hst hs.2
    exact hd.trans_lt (by linarith [(lt_div_iff₀' hk).mp hts])
  · exact tendsto_nhds_unique (hv 0) (by simp only [F.law_zero]; exact tendsto_const_nhds)
  · intro t ht
    apply tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_map (f := Prod.fst) continuous_fst).continuousAt.tendsto.comp
        (hv t))
    simpa only [Function.comp_def,F.law_fst _ ht] using
      (tendsto_const_nhds (x := F.Z.Q t) (f := atTop (α := ℕ)))

end Sequence
end
end LSV.Calibration.CIR
