/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoIntegrandCongruence

/-! Changes of representatives on space-time null sets and preservation
of the genuine stochastic integral on paths with the prescribed marginals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Function
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LSV

/-- Space-time representatives agree along almost every path for almost
every time when the price marginal is absolutely continuous at almost
every time. No restriction on the coupling with the factor is needed. -/
theorem price_marginal_representatives_agree
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν] (X : ℝ → Ω → ℝ)
    (hm : Measurable (fun w : ℝ × Ω => X w.1 w.2))
    (hMarg : ∀ᵐ s ∂ν, (μ.map (X s)).AbsolutelyContinuous volume)
    (f g : ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[ν.prod volume] g) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂ν, f (s, X s ω) = g (s, X s ω) := by
  have hsection := Measure.ae_ae_of_ae_prod he
  have hsource : ∀ᵐ s ∂ν, ∀ᵐ ω ∂μ, f (s, X s ω) = g (s, X s ω) := by
    filter_upwards [hMarg, hsection] with s hMarg he
    exact ae_of_ae_map (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable (hMarg.ae_eq he)
  have hpair : Measurable (fun w : ℝ × Ω => (w.1, X w.1 w.2)) := measurable_fst.prodMk hm
  have hprod := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hf.comp hpair) (hg.comp hpair))).2 hsource
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)

/-- A representative defined only up to almost-everywhere agreement on a
price interval agrees along the trajectory whenever the price lies there. -/
theorem price_marginal_local_representatives_agree
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν] (X : ℝ → Ω → ℝ)
    (hX : Measurable (fun w : ℝ × Ω => X w.1 w.2))
    (hMarg : ∀ᵐ t ∂ν, (μ.map (X t)).AbsolutelyContinuous volume)
    (J : Set ℝ) (hJ : MeasurableSet J) (F G : ℝ × ℝ → ℝ) (hF : Measurable F) (hG : Measurable G)
    (he : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, F (t,x) = G (t,x)) :
    ∀ᵐ w : ℝ × Ω ∂ν.prod μ, X w.1 w.2 ∈ J → F (w.1, X w.1 w.2) = G (w.1, X w.1 w.2) := by
  let Z := fun w : ℝ × Ω => (w.1, X w.1 w.2)
  have hZ : Measurable Z := measurable_fst.prodMk hX
  have hm : MeasurableSet {w : ℝ × Ω | X w.1 w.2 ∈ J → F (Z w) = G (Z w)} := by
    simpa only [Set.union_def, Set.mem_compl_iff, Set.mem_preimage, Set.mem_setOf_eq,
      Function.comp_apply, ← imp_iff_not_or] using
      (hX hJ).compl.union (measurableSet_eq_fun (hF.comp hZ) (hG.comp hZ))
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards [hMarg, he] with t ht he
  have hp := ht.ae_le ((ae_restrict_iff' hJ).mp he)
  exact ae_of_ae_map (hX.comp (measurable_const.prodMk measurable_id)).aemeasurable hp

/-- A local upper bound on the scalar marginal density converts spatial
integral bounds into occupation bounds. The time weight is arbitrary and
the factor and the other price need no joint density. -/
theorem price_marginal_lintegral_le_of_density_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν] (X : ℝ → Ω → ℝ)
    (hX : Measurable (fun w : ℝ × Ω => X w.1 w.2))
    (q G : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (hG : Measurable G)
    (A : ℝ → ℝ≥0∞) (hA : Measurable A) (J : Set ℝ) (hJ : MeasurableSet J) (c : ℝ≥0∞)
    (hMarg : ∀ᵐ s ∂ν, μ.map (X s) = volume.withDensity (fun x => q (s, x)))
    (hBound : ∀ᵐ s ∂ν, ∀ᵐ x ∂volume.restrict J, q (s, x) ≤ c) :
    (∫⁻ w : ℝ × Ω, A w.1 * (J.indicator (fun x => G (w.1, x))) (X w.1 w.2) ∂ν.prod μ) ≤
      c * ∫⁻ s, A s * (∫⁻ x in J, G (s, x)) ∂ν := by
  have hPair : Measurable (fun w : ℝ × Ω => (w.1, X w.1 w.2)) := measurable_fst.prodMk hX
  have hsel : Measurable (fun w : ℝ × Ω => (J.indicator (fun x => G (w.1, x))) (X w.1 w.2)) := by
    have he : (fun w : ℝ × Ω => (J.indicator (fun x => G (w.1, x))) (X w.1 w.2)) =
        (fun w => (Prod.snd ⁻¹' J).indicator G (w.1, X w.1 w.2)) := by
      funext w
      rfl
    rw [he]
    exact (hG.indicator (measurable_snd hJ)).comp hPair
  have hh : Measurable (fun w : ℝ × Ω => A w.1 * (J.indicator (fun x => G (w.1, x))) (X w.1 w.2)) :=
    (hA.comp measurable_fst).mul hsel
  have hT : Measurable (fun s => A s * (∫⁻ x in J, G (s, x))) :=
    hA.mul (hG.lintegral_prod_right' (ν := volume.restrict J))
  rw [lintegral_prod _ hh.aemeasurable, ← lintegral_const_mul c hT]
  apply lintegral_mono_ae
  filter_upwards [hMarg, hBound] with s hMarg hBound
  have hmap : Measurable (fun x : ℝ => (s, x)) := measurable_const.prodMk measurable_id
  have hXm : Measurable (X s) := hX.comp (measurable_const.prodMk measurable_id)
  have hspace : Measurable (fun x => G (s, x)) := hG.comp hmap
  have hqspace : Measurable (fun x => q (s, x)) := hq.comp hmap
  have hsm : Measurable (J.indicator (fun x => G (s, x))) := hspace.indicator hJ
  have hAlong : Measurable (fun ω => J.indicator (fun x => G (s, x)) (X s ω)) := hsm.comp hXm
  rw [lintegral_const_mul _ hAlong, ← lintegral_map' hsm.aemeasurable hXm.aemeasurable, hMarg,
    lintegral_withDensity_eq_lintegral_mul _ hqspace hsm]
  have hEq : (fun x => q (s, x) * J.indicator (fun y => G (s, y)) x) =
      J.indicator (fun x => q (s, x) * G (s, x)) := by
    funext x
    exact (indicator_mul_right J (fun y => q (s, y)) (fun y => G (s, y))).symm
  change A s * (∫⁻ x, q (s, x) * J.indicator (fun y => G (s, y)) x) ≤ _
  rw [hEq, lintegral_indicator hJ, mul_left_comm c, ← lintegral_const_mul _ hspace]
  have hmol : (∫⁻ x in J, q (s, x) * G (s, x)) ≤ ∫⁻ x in J, c * G (s, x) :=
    lintegral_mono_ae (hBound.mono (fun x hx => by gcongr))
  exact mul_le_mul_right hmol _

namespace OriginalLSVCoefficientValues

/-- A space-time product-null change of integrand preserves every finite
bracket-energy certificate of the original integral. -/
theorem IsFiniteBracketEnergyItoIntegral.congr_integrand_occupation_ae
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {θ F G : ℝ → Ω → ℝ} {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (h : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J)
    (hG : Measurable (fun w : ℝ × Ω => G w.1 w.2))
    (he : ∀ᵐ ω ∂μ, (fun s => F s ω) =ᵐ[volume.restrict (Ioc 0 d.T)] fun s => G s ω) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ G J := by
  have hp : (fun w : Ω × ℝ => F w.2 w.1) =ᵐ[μ.prod (volume.restrict (Ioc 0 d.T))]
      fun w => G w.2 w.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h.integrand_measurable.comp measurable_swap) (hG.comp measurable_swap))).2 he
  have hw : (fun w : Ω × ℝ => F w.2 w.1) =ᵐ[d.bracketEnergyMeasure μ θ] fun w => G w.2 w.1 :=
    (withDensity_absolutelyContinuous _ _).ae_eq hp
  obtain ⟨Fn, Jn, hJn, hJa, hE, hI⟩ := h.approximation
  refine ⟨hG, h.integrand_memLp.ae_eq hw, h.integral_memLp, Fn, Jn, hJn, hJa, ?_, hI⟩
  have heq (n : ℕ) : (∫ w, (Fn n w.2 w.1 - G w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) =
      ∫ w, (Fn n w.2 w.1 - F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ :=
    integral_congr_ae (hw.mono (fun _ h => by dsimp only at h ⊢; rw [h]))
  simpa only [heq] using hE

/-- Under relative completion, an occupation-null change of the integrand
preserves the local Itô integral, its stops and its actual compensator. -/
theorem IsContinuousLocalUnitClockItoIntegral.congr_integrand_occupation_ae
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ} {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (h : d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F J)
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (hG : Measurable (fun w : ℝ × Ω => G w.1 w.2))
    (he : ∀ᵐ ω ∂μ, (fun s => F s ω) =ᵐ[volume.restrict (Ioc 0 d.T)] fun s => G s ω) :
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W G J := by
  obtain ⟨σ, hσ, hm, hend, hJ⟩ := h
  refine ⟨σ, hσ, hm, hend, hJ.measurable_integral, hJ.integral_adapted, hJ.integral_martingale,
    fun n => (hJ.integral_property n).congr_integrand_occupation_ae hG he, ?_⟩
  intro n
  let θ := d.stoppedBracketDensity (fun _ _ => 1) (σ n)
  let Q := fun (t : Icc (0 : ℝ) d.T) ω => (J ω (min t (σ n ω)))^2 -
    ∫ s in Ioc 0 t.val, (G s ω)^2 * θ s ω
  have heq (t : Icc (0 : ℝ) d.T) : (fun ω => (J ω (min t (σ n ω)))^2 -
      ∫ s in Ioc 0 t.val, (F s ω)^2 * θ s ω) =ᵐ[μ] Q t := by
    filter_upwards [he] with ω hω
    dsimp only [Q]
    congr 1
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl t.property.2)
      hω).mono (fun _ h => by dsimp only at h ⊢; rw [h]))
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const (σ n)
    (d.finite_stoppingTime_measurable ℱ (σ n) (hσ n))
  have hQa : StronglyAdapted ℱ Q := by
    have hh := stronglyAdapted_relativeCompleted_of_ae μ ℱ Q (fun t =>
      (((hJ.integral_martingale n).stronglyAdapted t).mono (ℱ.le t)).measurable.pow_const 2 |>.sub
        ((hG.pow_const 2).mul hθm).stronglyMeasurable.integral_prod_left'.measurable)
      (fun t => ((hJ.integral_compensator n).stronglyAdapted t).aestronglyMeasurable.congr (heq t))
    rwa [hc] at hh
  exact (hJ.integral_compensator n).congr hQa heq

end OriginalLSVCoefficientValues
end LSV
