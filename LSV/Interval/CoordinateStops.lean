/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Diffusion
import LSV.ContinuousMartingalePairBoundedStops
import LSV.LocalMartingaleContinuousVersion
import LSV.PlanarPolynomialGenerator
import LSV.PlanarCenteredProductMartingale

/-! Adapted from LSV.Classical.WholeSpaceOriginalCoordinateLocalizers for a fixed integrable planar law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.Interval.Diffusion
noncomputable section

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : PlanarCoefficientField}
  {ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)} (H : Diffusion d hT c ν)

include H

theorem coordinate_stops [Fact ((0:ℝ) ≤ d.T)] :
    let μ : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ) := ν
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
       ∃V:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ,
         (∀i,StronglyAdapted ℱ (V i)) ∧ (∀i u,Continuous (V i · u)) ∧
         (∀i u,V i ⊥ u=0) ∧
         (∀i,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (V i) μ) ∧
         (∀ᵐu∂μ,∀i t,V i t u=c.pathCompensated d.T hT.le i t u) ∧
         ∃σ:ℕ→C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T,
           (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
           (∀n u,σ n u≤planarPathExit d.T hT.le (n+1:ℝ) u) ∧
           (∀ᵐu∂μ,Monotone (σ · u)) ∧ (∀ᵐu∂μ,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
           (∀n i t u,‖V i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
           ∀n i,Martingale (fun t u=>V i (min t (σ n u)) u) ℱ μ := by
  let μ : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ) := ν
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hi := H.generator
  have hcompact := H.compact
  have hr (i:Fin 2) : ∃V:Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ,
      StronglyAdapted ℱ V ∧ (∀u,Continuous (V · u)) ∧ (∀u,V ⊥ u=0) ∧
      (∀ᵐu∂μ,∀t,V t u=c.pathCompensated d.T hT.le i t u) ∧
      ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ V μ := by
    let M:=c.pathCompensated d.T hT.le i
    have hMa:StronglyAdapted ℱ M := by
      intro t
      apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)
      apply planarPathPast_stronglyMeasurable_of_measurable t (M t)
      · change Measurable (c.pathCompensated d.T hT.le i t)
        rw [←c.pathGeneratorCompensated_coordinate]
        exact c.pathGeneratorCompensated_measurable (planarPathCoordinate i) (planarPathCoordinate_smooth i) d.T hT.le t
      · exact c.pathCompensated_past d.T hT.le i t
    have hMl:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ M μ := by
      have hh:=d.planar_smooth_generator_local_martingale_of_compact_tests hT c ν hi hcompact
        (planarPathCoordinate i) (planarPathCoordinate_smooth i)
      rwa [c.pathGeneratorCompensated_coordinate] at hh
    have hdri:Integrable (c.drift i) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le ν) (planarPathMarginal_continuous d.T hT.le ν)) := by
      exact H.drift i
    have hgen : c.generator (planarPathCoordinate i)=c.drift i := funext (c.generator_coordinate i)
    have hGi:Integrable (c.generator (planarPathCoordinate i))
        ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le ν)
          (planarPathMarginal_continuous d.T hT.le ν)) := hgen.symm ▸ hdri
    have hMc:=c.pathGeneratorCompensated_continuous_time_of_occupation (planarPathCoordinate i)
      (planarPathCoordinate_smooth i) d.T hT.le ν hGi
    rw [c.pathGeneratorCompensated_coordinate] at hMc
    have hM0:∀u,M ⊥ u=0 := c.pathCompensated_zero d.T hT.le i
    obtain ⟨V,hVa,hVc,hV0,hVe,hVl⟩:=d.local_martingale_exists_regular_continuous_version hT μ ℱ M hMa hMl hMc hM0
    simp only [ℱ,relativeCompletedFiltration_idempotent] at hVa hVl
    exact ⟨V,hVa,hVc,hV0,hVe,hVl⟩
  choose V hVa hVc hV0 hVe hVl using hr
  obtain ⟨σ,hσ,hσm,hσend,hb,hσM⟩:=d.continuous_local_martingale_pair_common_bounded_stops
    hT μ ℱ V hVl hVa hVc hV0
  let χ:=fun n:ℕ=>planarPathExit d.T hT.le (n+1:ℝ)
  have hχ (n:ℕ):IsStoppingTime ℱ (fun u=>(χ n u:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le (n+1:ℝ) t)
  let ζ:=fun (n:ℕ) u=>min (σ n u) (χ n u)
  have hζ (n:ℕ):IsStoppingTime ℱ (fun u=>(ζ n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [ζ,WithTop.coe_min] using (hσ n).min (hχ n)
  refine ⟨V,hVa,hVc,hV0,hVl,ae_all_iff.mpr hVe,ζ,hζ,(fun n u=>min_le_right _ _),?_,?_,?_,?_⟩
  · filter_upwards [hσm] with u hu
    intro m n hmn
    apply min_le_min (hu hmn)
    exact energyLevelStop_mono_level (fun t (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>‖planarStoppedPath t v‖) u
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · filter_upwards [hσend] with u hu
    obtain ⟨N,hN⟩:=hu
    obtain ⟨K,hK⟩:=energyLevelStop_exhausts
      (fun t (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>‖planarStoppedPath t v‖) planarStoppedPath_norm_monotone u
    exact ⟨max N K,fun n hn=>by
      dsimp only [ζ,χ,planarPathExit]
      rw [hN n ((le_max_left N K).trans hn),hK n ((le_max_right N K).trans hn),min_self]⟩
  · intro n i t u
    have hh:=hb n i (min t (ζ n u)) u
    rw [min_eq_left ((min_le_right _ _).trans (min_le_left (σ n u) (χ n u)))] at hh
    exact hh
  · intro n i
    have hh:=d.continuous_martingale_stopped hT μ ℱ _ (hσM n i)
      (fun u=>(hVc i u).comp (continuous_id.min continuous_const)) (χ n) (hχ n)
    convert hh using 1
    funext t u
    congr 1
    dsimp only [ζ]
    ac_rfl

end
end LSV.Interval.Diffusion
