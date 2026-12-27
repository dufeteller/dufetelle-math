/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.CoordinateStops

/-! Adapted from LSV.Classical.WholeSpaceOriginalCovarianceMartingales for a fixed integrable planar law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.Interval.Diffusion
noncomputable section

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : PlanarCoefficientField}
  {ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)} (H : Diffusion d hT c ν)

structure Coordinates (_H : Diffusion d hT c ν) where
  coordinate:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ
  coordinate_adapted:∀i,StronglyAdapted
    (relativeCompletedFiltration (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
      (coordinate i)
  coordinate_continuous:∀i u,Continuous (coordinate i · u)
  coordinate_initial:∀i u,coordinate i ⟨0,le_rfl,hT.le⟩ u=0
  coordinate_original:∀ᵐu∂(ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),∀i t,
    coordinate i t u=c.pathCompensated d.T hT.le i t u
  coordinate_local:
    let : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
    ∀i,ProbabilityTheory.Locally (fun X=>Martingale X
      (relativeCompletedFiltration (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
      (relativeCompletedFiltration (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (coordinate i) (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
  covariance_local:
    let : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
    ∀i j,ProbabilityTheory.Locally (fun X=>Martingale X
      (relativeCompletedFiltration (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
      (relativeCompletedFiltration (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (planarNaturalPathFiltration d.T))
        (fun t u=>coordinate i t u*coordinate j t u-c.pathCovariance d.T hT.le
          (PlanarCoefficientField.coordinateCovarianceIndex i j) t u)
        (ν:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))


theorem coordinates [Fact ((0:ℝ) ≤ d.T)] : Nonempty (Coordinates H) := by
  obtain ⟨V,hVa,hVc,hV0,hVl,hVe,σ,hσ,hspace,hσm,hσend,hb,hσM⟩ := H.coordinate_stops
  let μ : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ) := ν
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hi := H.generator
  have hcompact := H.compact
  have hD := H.drift_integrable
  have hC := H.covariance_integrable
  have hQM (n:ℕ) (i j:Fin 2):Martingale
      (fun t u=>V i (min t (σ n u)) u*V j (min t (σ n u)) u-
        c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) (min t (σ n u)) u) ℱ μ := by
    apply d.planar_covariance_martingale_on_common_stop hT c ν hi hcompact hD hC V hVc hVe
      (σ n) (hσ n) (n+1) _ (hσM n) (n+1:ℝ) (hb n) i j
    simpa only [Nat.cast_add,Nat.cast_one] using hspace n
  refine ⟨⟨V,hVa,hVc,hV0,hVe,hVl,?_⟩⟩
  intro _ i j
  have hz:∀u,V i ⊥ u*V j ⊥ u-c.pathCovariance d.T hT.le
      (PlanarCoefficientField.coordinateCovarianceIndex i j) ⊥ u=0 := by
    intro u
    rw [hV0 i u,hV0 j u]
    change 0*0-c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) ⟨0,le_rfl,hT.le⟩ u=0
    rw [c.pathCovariance_zero,mul_zero,sub_zero]
  apply d.locally_martingale_of_compact_stops hT.le μ ℱ _ (ae_of_all _ hz) σ hσ hσm _ (fun n=>hQM n i j)
  filter_upwards [hσend] with u hu
  obtain ⟨N,hN⟩:=hu
  exact ⟨N,fun n hn=>congrArg Subtype.val (hN n hn)⟩

end
end LSV.Interval.Diffusion
