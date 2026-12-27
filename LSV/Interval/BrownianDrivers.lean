/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.BracketDrivers
import LSV.LocalizedGlobalBrownianReconstruction

/-! Adapted from LSV.Classical.OriginalGlobalBrownianReconstruction for a fixed integrable planar law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.Interval.Diffusion
noncomputable section

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : PlanarCoefficientField}
  {ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)} (H : Diffusion d hT c ν)

/-- Brownian reconstruction on the same original global path law, with
the actual original correlation and both actual diagonal densities.
The inverse integrals equal the original drift-compensated coordinates
on one event simultaneously for all times. -/
theorem reconstruct [Fact ((0 : ℝ) ≤ d.T)]
    (P : Coordinates H)
    (ρ : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ×ℝ) → ℝ)
    (hp : IsStronglyProgressive (planarNaturalPathFiltration d.T) ρ)
    (hb : ∀ t u, |ρ t u| ≤ 1)
    (hm : ∀ t u, H.density 1 t u = ρ t u * Real.sqrt (H.density 0 t u) *
      Real.sqrt (H.density 2 t u)) :
    let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := ν
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    ∃ W B I J : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => W u t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => B u t) ∧
      Martingale (fun t u => W u t * B u t - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le ρ) t u) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => W u t)
        (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (H.density 0 t u))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => B u t)
        (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (H.density 2 t u))) J ∧
      (∀ᵐ u ∂μ, ∀ t,
        I u t = c.pathCompensated d.T hT.le 0 t u ∧
        J u t = c.pathCompensated d.T hT.le 1 t u) := by
  classical
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := ν
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  obtain ⟨L, hdriver, hdensity⟩ := H.drivers P
  obtain ⟨A, ha, hc, hz, _, he⟩ := H.regular_covariances
  have hρ : IsStronglyProgressive ℱ ρ := by
    intro t
    exact (hp t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hmixed : (fun t u => ρ t u *
      Real.sqrt ((L 0).density t u) * Real.sqrt ((L 1).density t u)) =
      H.density 1 := by
    funext t u
    rw [hdensity 0, hdensity 1]
    exact (hm t u).symm
  have hAe : ∀ᵐ u ∂μ, ∀ t, A 1 t u = d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun t u => ρ t u *
        Real.sqrt ((L 0).density t u) * Real.sqrt ((L 1).density t u))) t u := by
    rw [hmixed]
    filter_upwards [he] with u hu
    exact fun t => (hu 1 t).trans (H.density_primitive 1 t u).symm
  have hAlocal : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t u => (L 0).driver t u * (L 1).driver t u - A 1 t u) μ := by
    rw [hdriver 0, hdriver 1]
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u => P.coordinate 0 t u * P.coordinate 1 t u -
        c.pathCovariance d.T hT.le 1 t u)
      _ (P.covariance_local 0 1)
    · intro u
      change P.coordinate 0 ⟨0, le_rfl, hT.le⟩ u * P.coordinate 1 ⟨0, le_rfl, hT.le⟩ u -
        c.pathCovariance d.T hT.le 1 ⟨0, le_rfl, hT.le⟩ u = 0
      rw [P.coordinate_initial 0 u, P.coordinate_initial 1 u]
      rw [c.pathCovariance_zero]
      ring
    · intro t
      exact ((P.coordinate_adapted 0 t).mul (P.coordinate_adapted 1 t)).sub (ha 1 t)
    · intro u
      exact ((P.coordinate_continuous 0 u).mul (P.coordinate_continuous 1 u)).sub (hc 1 u)
    · filter_upwards [he] with u hu
      exact fun t => by rw [hu 1 t]
  obtain ⟨W, B, I, J, hW, hB, hcorr, hI, hJ, hIJ⟩ :=
    d.local_drivers_exists_global_brownian_reconstruction hT μ ℱ (L 0) (L 1) (A 1)
      ρ (hc 1) (hz 1) hρ hb hAe hAlocal
  simp only [ℱ, relativeCompletedFiltration_idempotent] at hW hB hcorr hI hJ
  have hL0 : (L 0).density = H.density 0 := hdensity 0
  have hL1 : (L 1).density = H.density 2 := hdensity 1
  rw [hL0] at hI
  rw [hL1] at hJ
  refine ⟨W, B, I, J, hW, hB, hcorr, hI, hJ, ?_⟩
  filter_upwards [hIJ, P.coordinate_original] with u hu hv
  intro t
  constructor
  · exact (hu t).1.trans (by rw [hdriver 0]; exact hv 0 t)
  · exact (hu t).2.trans (by rw [hdriver 1]; exact hv 1 t)

end
end LSV.Interval.Diffusion
