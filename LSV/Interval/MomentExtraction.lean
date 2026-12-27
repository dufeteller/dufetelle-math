/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.DissipativeExistence

/-!
# One subsequence of joint laws at every positive maturity

Extract on the countable set of rational times in the compact set of
probabilities. The corrected moment equation transfers convergence to
every time for each test in the core. On the compact set of laws these
coordinates define an embedding, so no additional extraction depending
on time is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ}

theorem InteriorTest.Core.converges (hφ : InteriorTest.Core φ) (P : Potential d)
    {K : Set (ProbabilityMeasure (ℝ × ℝ))} (hK : IsCompact K)
    (hl : ∀ ν ∈ K, d.Lives ν) {u : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (hu : ∀ n, u n ∈ K) (h : ∀ i, CauchySeq (fun n => (φ i).value (u n))) :
    ∃ ν ∈ K, Tendsto u atTop (𝓝 ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G (ν : K) (i : ℕ) := (φ i).value ν.val
  have hG : Continuous G :=
    continuous_pi fun i => (φ i).continuous_value.comp continuous_subtype_val
  have he := hG.isClosedEmbedding (fun u v huv => Subtype.ext (hφ.separates P
    (hl _ u.property) (hl _ v.property) (congrFun huv)))
  let v (n : ℕ) : K := ⟨u n,hu n⟩
  choose F hF using fun i => cauchySeq_tendsto_of_complete (h i)
  have hv : Tendsto (G ∘ v) atTop (𝓝 F) := tendsto_pi_nhds.mpr hF
  obtain ⟨ν,hν⟩ := he.isClosed_range.mem_of_tendsto hv
    (Eventually.of_forall fun n => mem_range_self (v n))
  rw [← hν] at hv
  exact ⟨ν.val,ν.property,continuous_subtype_val.continuousAt.tendsto.comp
    (he.tendsto_nhds_iff.mpr hv)⟩

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)
  (B : Bounds P D) (A : Target d)
  {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)

include hM in
theorem moment_modulus (i : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ d.T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist ((φ i).value (S.law q n t)) ((φ i).value (S.law q n s)) <
      (φ i).speed B A * (t-s) + 2*ε := by
  filter_upwards [S.starts.eventually (gt_mem_nhds hs),eventually_ge_atTop i,
    S.balance_error q hM ε hε] with n hn hi he
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hs' : s ∈ Icc (S.W n).τ d.T := ⟨hn.le,hst.trans ht⟩
  have ht' : t ∈ Icc (S.W n).τ d.T := ⟨hn.le.trans hst,ht⟩
  have ha := S.predicted_bound B A n j hs' ht' hst
  rw [Real.dist_eq,InteriorTest.value,InteriorTest.value,S.law_moment q n ht',S.law_moment q n hs']
  change |S.observed q n j t - S.observed q n j s| < (φ j.val).speed B A * (t-s) + 2*ε
  rw [abs_lt]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_lt.mp (he j t ht')).1,(abs_lt.mp (he j t ht')).2,
    (abs_lt.mp (he j s hs')).1,(abs_lt.mp (he j s hs')).2]

include hM B A in
theorem law_subsequence (hφ : InteriorTest.Core φ)
    (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t ∈ Ioc 0 d.T,
      ∃ ν : ProbabilityMeasure (ℝ × ℝ), d.Lives ν ∧
        Tendsto (fun n => S.law q (σ n) t) atTop (𝓝 ν) := by
  obtain ⟨K,hK,_,hl,hu⟩ := S.compact_laws q hQ hμ hM
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (n : ℕ) (s : ℚ) : K := ⟨S.law q n s,hu n s⟩
  obtain ⟨v,σ,hσ,hv⟩ := CompactSpace.tendsto_subseq U
  refine ⟨σ,hσ,fun t ht => ?_⟩
  suffices hh : ∀ i, CauchySeq (fun n => (φ i).value (S.law q (σ n) t)) by
    obtain ⟨ν,hν,h⟩ := hφ.converges P hK hl (fun n => hu (σ n) t) hh
    exact ⟨ν,hl _ hν,h⟩
  intro i
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let k := (φ i).speed B A
  let δ := (ε/8)/(|k|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,hst⟩ := exists_rat_btwn (max_lt ht.1 (sub_lt_self t hd))
  obtain ⟨hs₀,hs'⟩ := max_lt_iff.mp hs
  have hk : k * (t-s) < ε/8 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < |k|+1)).mp
      (show t-s < δ by linarith)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self k) (sub_nonneg.mpr hst.le)]
  have he := hσ.tendsto_atTop.eventually
    (S.moment_modulus q B A hM i hs₀ hst.le ht.2 (show 0 < ε/16 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let F (t : ℝ) (n : ℕ) := (φ i).value (S.law q (σ n) t)
  have hv' : Tendsto (F s) atTop (𝓝 ((φ i).value (v s).val)) :=
    ((φ i).continuous_value.comp continuous_subtype_val).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp hv s)
  obtain ⟨M,hM'⟩ := Metric.cauchySeq_iff.mp hv'.cauchySeq (ε/2) (by positivity)
  have hn (n : ℕ) (h : N ≤ n) : dist (F t n) (F s n) < ε/4 := by
    exact (hN n h).trans (show k * (t-s) + 2*(ε/16) < ε/4 by linarith)
  refine ⟨max N M,fun m hm n hn' => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  calc
    _ ≤ dist (F t m) (F s m) + dist (F s m) (F t n) := dist_triangle _ _ _
    _ ≤ dist (F t m) (F s m) + (dist (F s m) (F s n) + dist (F s n) (F t n)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by rw [dist_comm (F s n)]; linarith [hn m hm₁,hn n hn₁,hM' m hm₂ n hn₂]

end Approximation
end
end LSV.Interval
