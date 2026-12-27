/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorPathLaw
import LSV.StrongExistence.LocalUnitClockPullback
import LSV.LocalizedLocalDriverContinuousIntegral

/-! Local Itô integrals on the state and noise path space. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- A local integral certificate gives finite energy along almost every
entire path, even when the unstopped energy has infinite expectation. -/
theorem IsContinuousLocalUnitClockItoIntegral.pathwise_energy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W F J) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s => (F s ω)^2) (Ioc 0 d.T) := by
  obtain ⟨σ,hσ,_,hend,hJ⟩ := hJ
  have hn (n : ℕ) : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s => (F s ω)^2 * d.stoppedBracketDensity (fun _ _ => 1) (σ n) s ω) (Ioc 0 d.T) := by
    have hm := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const (σ n)
      (d.finite_stoppingTime_measurable ℱ (σ n) (hσ n))
    have hθ : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
        0 ≤ d.stoppedBracketDensity (fun _ _ => 1) (σ n) w.2 w.1 :=
      ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    exact (d.bracketEnergy_memLp_integrable_square μ _ F hm hθ
      (hJ.integral_property n).integrand_memLp).prod_right_ae
  filter_upwards [hend,ae_all_iff.mpr hn] with ω hω hi
  obtain ⟨n,hn⟩ := hω
  apply (hi n).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  have hle : s ≤ (σ n ω).val := (hn n le_rfl).symm ▸ hs.2
  simp [stoppedBracketDensity, hle]

private theorem locally_of_martingale_zero [Fact ((0 : ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (h₀ : ∀ᵐ ω ∂μ, W ⟨0,le_rfl,hT.le⟩ ω = 0) :
    Locally (fun P => Martingale P ℱ μ) ℱ W μ := by
  let τ : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  have ht (t : Icc (0 : ℝ) d.T) : min t τ = t := min_eq_left t.2.2
  exact d.locally_martingale_of_compact_stops hT.le μ ℱ W h₀
    (fun _ _ => τ) (fun _ => isStoppingTime_const ℱ _) (ae_of_all _ (fun _ => monotone_const))
    (ae_of_all _ (fun _ => ⟨0,fun _ _ => rfl⟩)) (fun _ => by simpa only [ht] using hW)

/-- A progressive integrand of pathwise finite energy has an actual local
Itô integral in the corresponding completed filtration. -/
theorem brownian_exists_continuous_local_unitClockIntegral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hWc : ∀ ω, Continuous (W · ω))
    (hW₀ : ∀ ω, W ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hU : IsStronglyProgressive ℱ U)
    (he : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s => (d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃ J : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (d.progressiveRealExtension hT.le U) J := by
  let : Fact ((0 : ℝ) ≤ d.T) := ⟨hT.le⟩
  have hM := locally_of_martingale_zero (hT := hT) μ ℱ W hW.martingale (ae_of_all _ hW₀)
  have hQ := locally_of_martingale_zero (hT := hT) μ ℱ
    (fun t ω => (W t ω)^2 - t.val) hW.square_martingale
    (ae_of_all _ (fun ω => by simp [hW₀ ω]))
  have hp : ∀ᵐ ω ∂μ, IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => (d.progressiveRealExtension hT.le U s ω)^2 * 1) (Ioc 0 d.T) :=
    he.mono (fun _ h => ⟨integrableOn_const (by simp [Real.volume_Ioc]),by simpa only [mul_one]⟩)
  have hA : ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      t.val = d.bracketDensityPrimitive (fun _ _ => (1 : ℝ)) t ω :=
    ae_of_all _ (fun _ t => by simp [bracketDensityPrimitive,t.2.1])
  obtain ⟨J,hJm,hJa,σ,hσ,hm,hend,hJ⟩ := d.local_driver_exists_continuous_integral
    hT μ ℱ W (fun t _ => t.val) hWc hW₀ (fun _ => stronglyMeasurable_const)
    (fun _ => continuous_subtype_val) (fun _ _ _ h => h) (fun _ => rfl) hM hQ U (fun _ _ => 1)
    hU (fun _ => stronglyMeasurable_const) (fun _ _ => zero_le_one) hp hA
  exact ⟨J,σ,hσ,hm,hend,⟨hJm,hJa,fun n => (hJ n).1,fun n => (hJ n).2.1,
    fun n => (hJ n).2.2⟩⟩

/-- The same integral certificate holds in the relative completion. -/
theorem IsContinuousLocalUnitClockItoIntegral.relativeCompleted
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U : Icc (0 : ℝ) d.T → Ω → ℝ} {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) J)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hU : IsStronglyProgressive ℱ U) :
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
      (d.progressiveRealExtension hT.le U) J :=
  hJ.pullback (hT := hT) hW.stronglyAdapted hWc hU id measurable_id HasLaw.id
    (fun t => measurable_id.mono (le_relativeCompletedFiltration μ ℱ t) le_rfl)
    (relativeCompletedFiltration_idempotent μ ℱ) W hW.relativeCompleted hWc
    (ae_of_all _ (fun _ _ => rfl))

/-- A continuous Brownian driver initialized almost surely admits a local
integral of any progressive integrand of almost surely finite energy. -/
theorem brownian_exists_continuous_local_unitClockIntegral_of_ae
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (V U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hV : FiniteHorizonBrownian d.T hT.le ν 𝒢 V) (hVc : ∀ w, Continuous (V · w))
    (hU : IsStronglyProgressive 𝒢 U)
    (henergy : ∀ᵐ w ∂ν, IntegrableOn
      (fun s => (d.progressiveRealExtension hT.le U s w)^2) (Ioc 0 d.T)) :
    ∃ J : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le ν (relativeCompletedFiltration ν 𝒢) V
        (d.progressiveRealExtension hT.le U) J := by
  let 𝒢c := relativeCompletedFiltration ν 𝒢
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let V₀ (t : Icc (0 : ℝ) d.T) (z : Ω) := V t z - V t₀ z
  have hV₀c (z : Ω) : Continuous (V₀ · z) := (hVc z).sub continuous_const
  have hV₀a : StronglyAdapted 𝒢 V₀ := fun t => (hV.stronglyAdapted t).sub
    ((hV.stronglyAdapted t₀).mono (𝒢.mono (show t₀ ≤ t from t.2.1)))
  have hV₀inc (s t : Icc (0 : ℝ) d.T) : (fun z => V₀ t z - V₀ s z) =
      fun z => V t z - V s z := by
    funext z
    dsimp [V₀]
    ring
  have hV₀ : FiniteHorizonBrownian d.T hT.le ν 𝒢 V₀ :=
    ⟨hV₀a,ae_of_all _ hV₀c,ae_of_all _ (fun z => sub_self (V t₀ z)),
      fun s t hst => by rw [hV₀inc]; exact hV.increment_law s t hst,
      fun s t hst => by rw [hV₀inc]; exact hV.increment_indep s t hst⟩
  have hEven (z : Ω) : V t₀ z = 0 → ∀ t, V₀ t z = V t z := by
    intro hz t
    simp [V₀,hz]
  have hVeq : ∀ᵐ z ∂ν, ∀ t, V₀ t z = V t z := hV.zero_ae.mono hEven
  obtain ⟨J',hJ'⟩ := d.brownian_exists_continuous_local_unitClockIntegral (hT := hT)
    ν 𝒢 V₀ U hV₀ hV₀c (fun z => sub_self (V t₀ z)) hU henergy
  have hcomplete := relativeCompletedFiltration_idempotent ν 𝒢
  have hUc : IsStronglyProgressive 𝒢c U := fun t =>
    (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration ν 𝒢 t)))
  have hJ'V := hJ'.pullback (hT := hT) hV₀.relativeCompleted.stronglyAdapted hV₀c hUc
    id measurable_id HasLaw.id (fun _ => measurable_id) hcomplete V hV.relativeCompleted hVc hVeq
  exact ⟨J',hJ'V⟩

/-- Restrict a local integral to an adapted image. Construct the integral
there from its pathwise energy and identify the pullback with the original
integral by uniqueness. The source localizing sequence may use extra
randomness and is never required to descend through the image map. -/
theorem IsContinuousLocalUnitClockItoIntegral.descend
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω'))
    (Z : Ω → Ω') (hZ : Measurable Z) (hLaw : HasLaw Z ν μ)
    (hpast : ∀ t, Measurable[ℱ t,𝒢 t] Z)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (V U : Icc (0 : ℝ) d.T → Ω' → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hV : FiniteHorizonBrownian d.T hT.le ν 𝒢 V)
    (hWc : ∀ ω, Continuous (W · ω)) (hVc : ∀ z, Continuous (V · z))
    (hWU : ∀ᵐ ω ∂μ, ∀ t, V t (Z ω) = W t ω)
    (hU : IsStronglyProgressive 𝒢 U)
    (J : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => U t (Z ω))) J) :
    ∃ J' : Ω' → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le ν (relativeCompletedFiltration ν 𝒢) V
        (d.progressiveRealExtension hT.le U) J' ∧
      ∀ᵐ ω ∂μ, ∀ t, J' (Z ω) t = J ω t := by
  let ℱc := relativeCompletedFiltration μ ℱ
  have hUm := d.progressiveRealExtension_measurable hT.le 𝒢 U hU
  have hm : MeasurableSet {z : Ω' | IntegrableOn
      (fun s => (d.progressiveRealExtension hT.le U s z)^2) (Ioc 0 d.T)} :=
    measurableSet_integrable ((hUm.comp measurable_swap).pow_const 2).stronglyMeasurable
  have he : ∀ᵐ z ∂ν, IntegrableOn
      (fun s => (d.progressiveRealExtension hT.le U s z)^2) (Ioc 0 d.T) := by
    rw [← hLaw.map_eq]
    exact (ae_map_iff hZ.aemeasurable hm).2 (hJ.pathwise_energy (hT := hT))
  obtain ⟨J',hJ'V⟩ := d.brownian_exists_continuous_local_unitClockIntegral_of_ae (hT := hT)
    ν 𝒢 V U hV hVc hU he
  let 𝒢c := relativeCompletedFiltration ν 𝒢
  have hUc : IsStronglyProgressive 𝒢c U := fun t =>
    (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration ν 𝒢 t)))
  have hZc (t : Icc (0 : ℝ) d.T) : Measurable[ℱc t,𝒢c t] Z :=
    measurable_relativeAeSigma_pullback (ℱ t) (𝒢 t) ν μ Z hZ hLaw (hpast t)
  have hNew := hJ'V.pullback (hT := hT) hV.relativeCompleted.stronglyAdapted hVc hUc
    Z hZ hLaw hZc (relativeCompletedFiltration_idempotent μ ℱ) W hW.relativeCompleted hWc hWU
  have hUs : IsStronglyProgressive ℱ (fun t ω => U t (Z ω)) := by
    intro t
    exact (hU t).comp_measurable (measurable_fst.prodMk ((hpast t).comp measurable_snd))
  have hSource := hJ.relativeCompleted (hT := hT) hW hWc hUs
  have hUsc : IsStronglyProgressive ℱc (fun t ω => U t (Z ω)) := fun t =>
    (hUs t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  refine ⟨J',hJ'V,?_⟩
  exact hNew.unique (hT := hT) hSource hW.relativeCompleted.martingale
    hW.relativeCompleted.square_martingale hW.relativeCompleted.memLp_two hWc hUsc

end LSV.OriginalLSVCoefficientValues
