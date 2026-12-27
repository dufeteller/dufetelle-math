/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.CanonicalBrownian

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.HestonPreparation

/-- Fixed-law reconstruction with a measurable state-dependent correlation.
The stochastic infrastructure already accepts a progressive correlation. -/
theorem positive_canonical_brownian_reconstruction
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    [Fact ((0 : ℝ) ≤ d.T)] (c : PlanarCoefficientField)
    (P : ProbabilityMeasure (Path d.T))
    (hC : ∀k,Integrable (c.covariance k) (occupation d.T hT.le P))
    (hpos : ∀i w,0<c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) w)
    (V : CanonicalCovarianceCertificate d hT c P)
    (ρ : ℝ × (ℝ × ℝ) → ℝ) (hρm : Measurable ρ) (hρb : ∀ w, |ρ w|≤1)
    (hmix : ∀w,c.covariance 1 w=ρ w*Real.sqrt (c.covariance 0 w)*Real.sqrt (c.covariance 2 w)) :
    let μ : Measure (Path d.T) := P
    let ℱ := completedNatural d.T P
    ∃ W B I J : Path d.T→C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u=>W u t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u=>B u t) ∧
      Martingale (fun t u=>W u t*B u t-d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun t u=>ρ (t.1,u t))) t u) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u=>W u t)
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d c 0 t u))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u=>B u t)
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d c 2 t u))) J ∧
      (∀ᵐu∂μ,∀t,I u t=c.pathCompensated d.T hT.le 0 t u ∧
        J u t=c.pathCompensated d.T hT.le 1 t u) := by
  classical
  let μ : Measure (Path d.T) := P
  let ℱ := completedNatural d.T P
  obtain ⟨L,hdriver,hdensity⟩ := canonical_positive_drivers d hT c P hC hpos V
  obtain ⟨A,ha,hc,hz,_,he⟩ := canonical_regular_covariances d hT c P hC hpos
  have hρn : IsStronglyProgressive (planarNaturalPathFiltration d.T)
      (fun t u=>ρ (t.1,u t)) := planarPathCoefficient_progressive d.T ρ hρm
  have hρ : IsStronglyProgressive ℱ (fun t u=>ρ (t.1,u t)) := by
    intro t
    exact (hρn t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hL0 : (L 0).density=covProcess d c 0 := by
    simpa [PlanarCoefficientField.coordinateCovarianceIndex] using hdensity 0
  have hL1 : (L 1).density=covProcess d c 2 := by
    simpa [PlanarCoefficientField.coordinateCovarianceIndex] using hdensity 1
  have hmixed : (fun t u=>ρ (t.1,u t)*Real.sqrt ((L 0).density t u)*Real.sqrt ((L 1).density t u))=covProcess d c 1 := by
    funext t u
    rw [hL0,hL1]
    exact (hmix (t.1,u t)).symm
  have hAe : ∀ᵐu∂μ,∀t,A 1 t u=d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun t u=>ρ (t.1,u t)*Real.sqrt ((L 0).density t u)*Real.sqrt ((L 1).density t u))) t u := by
    rw [hmixed]
    filter_upwards [he] with u hu
    exact fun t=>(hu 1 t).trans (covProcess_primitive d hT c 1 t u).symm
  have hAlocal : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
      (fun t u=>(L 0).driver t u*(L 1).driver t u-A 1 t u) μ := by
    rw [hdriver 0,hdriver 1]
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u=>V.coordinate 0 t u*V.coordinate 1 t u-c.pathCovariance d.T hT.le 1 t u)
      _ (by simpa [PlanarCoefficientField.coordinateCovarianceIndex] using V.local_covariance 0 1)
    · intro u
      rw [V.zero 0 u,V.zero 1 u]
      change 0*0-c.pathCovariance d.T hT.le 1 ⟨0,le_rfl,hT.le⟩ u=0
      rw [c.pathCovariance_zero,mul_zero,sub_zero]
    · intro t
      exact ((V.adapted 0 t).mul (V.adapted 1 t)).sub (ha 1 t)
    · intro u
      exact ((V.continuous 0 u).mul (V.continuous 1 u)).sub (hc 1 u)
    · filter_upwards [he] with u hu
      exact fun t=>by rw [hu 1 t]
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hIJ⟩ :=
    d.local_drivers_exists_global_brownian_reconstruction hT μ ℱ (L 0) (L 1) (A 1)
      (fun t u=>ρ (t.1,u t)) (hc 1) (hz 1) hρ (fun t u=>hρb (t.1,u t)) hAe hAlocal
  simp only [μ,ℱ,completedNatural,relativeCompletedFiltration_idempotent] at hW hB hcorr hI hJ
  rw [hL0] at hI
  rw [hL1] at hJ
  refine ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,?_⟩
  filter_upwards [hIJ,V.actual] with u hu hv
  intro t
  exact ⟨(hu t).1.trans (by rw [hdriver 0]; exact hv 0 t),
    (hu t).2.trans (by rw [hdriver 1]; exact hv 1 t)⟩

end
end LSV.PositiveFactor.Scaffold
