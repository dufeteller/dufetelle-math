/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedCompactCertificate
import LSV.LocalizedBoundedUnitClockStops
import LSV.LocalizedOptionalExpectation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A zero-started, adapted local martingale with almost-surely continuous
paths has a single continuous, everywhere zero-started local-martingale
version in the constructed relative completion. No square compensator is used. -/
theorem local_martingale_exists_regular_continuous_version
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (ha:StronglyAdapted ℱ M)
    (hM:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ M μ)
    (hc:∀ᵐu∂μ,Continuous (M · u)) (h0:∀u,M ⊥ u=0) :
    ∃V:Icc (0:ℝ) d.T→Ω→ℝ,
      StronglyAdapted (relativeCompletedFiltration μ ℱ) V ∧
      (∀u,Continuous (V · u)) ∧ (∀u,V ⊥ u=0) ∧
      (∀ᵐu∂μ,∀t,V t u=M t u) ∧
      ProbabilityTheory.Locally (fun X=>Martingale X (relativeCompletedFiltration μ ℱ) μ)
        (relativeCompletedFiltration μ ℱ) V μ := by
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T M
    (fun t=>((ha t).mono (ℱ.le t)).measurable) hc
  let W:=fun t u=>B u t
  have hWa:StronglyAdapted (relativeCompletedFiltration μ ℱ) W :=
    stronglyAdapted_relativeCompleted_of_ae μ ℱ W
      (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
      (fun t=>(ha t).aestronglyMeasurable.congr (hBe.mono (fun u hu=>(hu t).symm)))
  have hW0:∀ᵐu∂μ,W ⊥ u=0 := hBe.mono (fun u hu=>(hu ⊥).trans (h0 u))
  let V:=initialZeroVersion W
  have hVa:=initialZeroVersion_adapted (relativeCompletedFiltration μ ℱ) W hWa
  have hVc:∀u,Continuous (V · u) := initialZeroVersion_continuous W (fun u=>(B u).continuous)
  have hV0:∀u,V ⊥ u=0 := initialZeroVersion_initial W
  have hVe:∀ᵐu∂μ,∀t,V t u=M t u := by
    filter_upwards [initialZeroVersion_ae_eq μ W hW0,hBe] with u hu hv
    exact fun t=>(hu t).trans (hv t)
  exact ⟨V, hVa, hVc, hV0, hVe,
    locally_martingale_relativeCompleted_of_indistinguishable μ ℱ M V hM hVa hVc hVe⟩

end OriginalLSVCoefficientValues

/-- On any nonnegative finite horizon, an adapted local martingale with
almost-surely continuous paths has an indistinguishable continuous local
martingale version on the relative completion. -/
theorem exists_continuous_local_martingale_relativeCompleted {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) [Fact (0 ≤ T)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0 : ℝ) T → Ω → ℝ) (ha : StronglyAdapted ℱ M)
    (hM : Locally (fun X => Martingale X ℱ μ) ℱ M μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (M · ω)) :
    ∃ V : Icc (0 : ℝ) T → Ω → ℝ,
      StronglyAdapted (relativeCompletedFiltration μ ℱ) V ∧
      (∀ ω, Continuous (V · ω)) ∧ (∀ᵐ ω ∂μ, ∀ t, V t ω = M t ω) ∧
      Locally (fun X => Martingale X (relativeCompletedFiltration μ ℱ) μ)
        (relativeCompletedFiltration μ ℱ) V μ := by
  obtain ⟨B, hBm, hBe⟩ := exists_measurable_continuous_path_version μ T M
    (fun t => ((ha t).mono (ℱ.le t)).measurable) hc
  let V := fun t ω => B ω t
  have hVa : StronglyAdapted (relativeCompletedFiltration μ ℱ) V :=
    stronglyAdapted_relativeCompleted_of_ae μ ℱ V
      (fun t => (ContinuousMap.measurable_eval t).comp hBm)
      (fun t => (ha t).aestronglyMeasurable.congr (hBe.mono (fun _ h => (h t).symm)))
  have hVc (ω : Ω) : Continuous (V · ω) := (B ω).continuous
  exact ⟨V, hVa, hVc, hBe,
    locally_martingale_relativeCompleted_of_indistinguishable μ ℱ M V hM hVa hVc hBe⟩

end
end LSV
