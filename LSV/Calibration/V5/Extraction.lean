/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Modulus

/-!
# Simultaneous extraction of the joint laws at every maturity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


theorem law_zero (n : ℕ) : F.law n 0 = μ := by simp [law]

theorem law_fst (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) : (F.law n t).map Prod.fst = Z.Q t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rw [F.law_zero]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,← Z.joint,Measure.map_map measurable_fst Z.mw,← Z.price]
    exact Measure.map_congr (Z.initial.mono fun _ h => h.symm)
  rw [law,dite_eq_left (show t ∈ Ioc 0 d.T from ⟨h,ht.2⟩)]
  exact Stage.joint_fst _ _ _

theorem extract (hφ : Tests.Core φ) {K : Set (ProbabilityMeasure (ℝ × ℝ))}
    (hK : IsCompact K) (hu : ∀ n t, F.law n t ∈ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t : ℝ, ∃ ν ∈ K,
      Tendsto (fun n => F.law (σ n) t) atTop (𝓝 ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (n : ℕ) (s : ℚ) : K := ⟨F.law n s,hu n s⟩
  obtain ⟨v,σ,hσ,hv⟩ := CompactSpace.tendsto_subseq U
  refine ⟨σ,hσ,fun t => ?_⟩
  by_cases ht : t ∈ Ioc 0 d.T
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
      ContinuousOn ν (Icc 0 d.T) ∧ ν 0 = μ ∧ (∀ t, d.Lives (ν t)) ∧
      (∀ t ∈ Icc 0 d.T, (ν t).map Prod.fst = Z.Q t) ∧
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
    suffices ContinuousOn f (Icc 0 d.T) from continuous_subtype_val.comp_continuousOn this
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
      (tendsto_const_nhds (x := Z.Q t) (f := atTop (α := ℕ)))

end Sequence
end
end LSV.Calibration.V5
