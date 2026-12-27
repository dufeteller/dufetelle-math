/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JetDensity

/-!
# Recover a weakly continuous curve without a separate limit of curves

At positive times the limiting moments belong to the closed image of
one compact set of probability measures. At zero this is automatic
from the chosen initial moments. Invert the moment map on this compact
set. The inverse is continuous since the core separates the laws.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {φ : ℕ → InteriorTest d} {Q : ℝ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {L : ℝ} {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}

theorem DensityLimit.rhs_continuous (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) (f : InteriorTest d) :
    ContinuousOn (f.rhs B A μ p) (Icc 0 d.T) := by
  have hi := (H.rates B A f).1
  rw [← uIcc_of_le d.T_pos.le] at hi
  have hh := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le d.T_pos.le] at hh
  unfold InteriorTest.rhs
  apply continuousOn_const.add
  exact hh.congr fun s hs => (intervalIntegral.integral_of_le hs.1).symm

theorem InteriorTest.Core.recover (hφ : InteriorTest.Core φ) (P : Potential d)
    {K : Set (ProbabilityMeasure (ℝ × ℝ))} (hK : IsCompact K) (hμ : μ ∈ K)
    (hl : ∀ ν ∈ K, d.Lives ν) (F : ℝ → ℕ → ℝ)
    (hc : ContinuousOn F (Icc 0 d.T)) (h₀ : ∀ i, (φ i).value μ = F 0 i)
    (h : ∀ t ∈ Ioc 0 d.T, ∃ u : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, u n ∈ K) ∧ ∀ i, Tendsto (fun n => (φ i).value (u n)) atTop (𝓝 (F t i))) :
    ∃ C : ℝ → ProbabilityMeasure (ℝ × ℝ), ContinuousOn C (Icc 0 d.T) ∧ C 0 = μ ∧
      (∀ t, d.Lives (C t)) ∧ ∀ t ∈ Icc 0 d.T, ∀ i, (φ i).value (C t) = F t i := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G (ν : K) (i : ℕ) := (φ i).value ν.val
  have hG : Continuous G :=
    continuous_pi fun i => (φ i).continuous_value.comp continuous_subtype_val
  have he := hG.isClosedEmbedding (fun u v huv => Subtype.ext (hφ.separates P
    (hl _ u.property) (hl _ v.property) (congrFun huv)))
  have hr (t : ℝ) : ∃ ν : K, t ∈ Icc 0 d.T → G ν = F t := by
    by_cases ht : t ∈ Icc 0 d.T
    · rcases ht.1.eq_or_lt with h' | h'
      · subst t
        exact ⟨⟨μ,hμ⟩,fun _ => funext h₀⟩
      obtain ⟨u,hu,ht'⟩ := h t ⟨h',ht.2⟩
      let v (n : ℕ) : K := ⟨u n,hu n⟩
      have hv : Tendsto (fun n => G (v n)) atTop (𝓝 (F t)) := tendsto_pi_nhds.mpr ht'
      obtain ⟨ν,hν⟩ := he.isClosed_range.mem_of_tendsto hv
        (Eventually.of_forall fun n => mem_range_self (v n))
      exact ⟨ν,fun _ => hν⟩
    exact ⟨⟨μ,hμ⟩,fun h' => (ht h').elim⟩
  choose v hv using hr
  have hvc : ContinuousOn v (Icc 0 d.T) :=
    he.isEmbedding.continuousOn_iff.mpr (hc.congr fun _ ht => hv _ ht)
  have he₀ : v 0 = ⟨μ,hμ⟩ :=
    he.injective ((hv 0 ⟨le_rfl,d.T_pos.le⟩).trans (funext h₀).symm)
  exact ⟨fun t => (v t).val,continuous_subtype_val.comp_continuousOn hvc,
    congrArg Subtype.val he₀,fun t => hl _ (v t).property,fun t ht i => congrFun (hv t ht) i⟩


namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)
  (B : Bounds P D) (A : Target d)
  {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
  (H : DensityLimit P (fun n => S.density q (σ n)) p)
  {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)

include hσ H in
theorem slice_projection (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) :
    ∀ᵐ t ∂d.clock, (d.sliceLaw p t).map Prod.fst = (Q t : Measure ℝ) := by
  have hh : ∀ᵐ w ∂d.base, ∀ᶠ n in atTop, d.marginal (S.density q (σ n)) w = q.q w := by
    rw [d.base_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.ae_clock] with w hw
    exact hσ.eventually ((S.eventually_calibrated q w.1 hw).mono fun _ h => h.2 w.2)
  filter_upwards [H.price_density q.q hh,d.slice_integrable H.strong.1,d.ae_clock] with t he hi ht
  rw [d.slice_marginal hp hi (ae_of_all _ fun _ => h₀ _),← q.law t ht]
  exact withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx)

include hσ H hM in
theorem recover (hφ : InteriorTest.Core φ) (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) :
    ∃ C : ℝ → ProbabilityMeasure (ℝ × ℝ), ContinuousOn C (Icc 0 d.T) ∧ C 0 = μ ∧
      (∀ t, d.Lives (C t)) ∧ (∀ t ∈ Icc 0 d.T, (C t).map Prod.fst = Q t) ∧
      (∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t) ∧
      ∀ t ∈ Icc 0 d.T, ∀ i, (φ i).value (C t) = (φ i).rhs B A μ p t := by
  obtain ⟨K,hK,hm,hl,hh⟩ := S.compact_laws q hQ hμ hM
  let F (t : ℝ) (i : ℕ) := (φ i).rhs B A μ p t
  have hc : ContinuousOn F (Icc 0 d.T) := continuousOn_pi.mpr fun i =>
    H.rhs_continuous B A μ (φ i)
  have he (i : ℕ) : (φ i).value μ = F 0 i := by
    simp [F,InteriorTest.rhs,InteriorTest.value]
  have hr (t : ℝ) (ht : t ∈ Ioc 0 d.T) : ∃ u : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, u n ∈ K) ∧ ∀ i, Tendsto (fun n => (φ i).value (u n)) atTop (𝓝 (F t i)) := by
    refine ⟨fun n => S.law q (σ n) t,fun n => hh _ _,fun i =>
      (S.test_limit q B A hσ H hM i t ht).congr' ?_⟩
    filter_upwards [(S.starts.comp hσ).eventually (gt_mem_nhds ht.1)] with n hn
    exact (S.law_moment q (σ n) ⟨hn.le,ht.2⟩ (φ i)).symm
  obtain ⟨C,hC,hC₀,hl',hF⟩ := hφ.recover P hK hm hl F hc he hr
  have hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t := by
    filter_upwards [S.slice_projection q hσ H hp h₀,S.slice_balance q B A hσ H hM,
      ae_restrict_mem measurableSet_Icc] with t ht hb ht'
    have hprob : IsProbabilityMeasure (d.sliceLaw p t) := by
      have ht₁ := congrArg (fun m : Measure ℝ => m univ) ht
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
        measure_univ] at ht₁
      exact ⟨ht₁⟩
    let ν : ProbabilityMeasure (ℝ × ℝ) := ⟨d.sliceLaw p t,hprob⟩
    have hu : C t = ν := by
      refine hφ.separates P (hl' t) (d.slice_lives p t) (fun i => (hF t ht' i).trans ?_)
      change (φ i).rhs B A μ p t = ∫ z, (φ i).φ z ∂d.sliceLaw p t
      rw [Model.sliceLaw,integral_withDensity_ofReal _ _
        (Model.slice_measurable hp t).aemeasurable (ae_of_all _ fun _ => h₀ _)]
      exact (hb i).symm
    rw [hu]
    rfl
  exact ⟨C,hC,hC₀,hl',S.limit_calibration q hσ H hp C hC hQ hlaw,hlaw,hF⟩

end Approximation
end
end LSV.Interval
