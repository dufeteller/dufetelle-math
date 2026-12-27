/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.CoordinateProducts
import LSV.LocalMartingaleIndistinguishable
import LSV.RegularProgressivePrimitive
import LSV.LocalizedBracketNormalization

/-! Adapted from LSV.Classical.OriginalGlobalBracketDrivers for a fixed integrable planar law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.Interval.Diffusion
noncomputable section

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : PlanarCoefficientField}
  {ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)} (H : Diffusion d hT c ν)

/-- The original covariance density evaluated on the canonical path. -/
def density (_H : Diffusion d hT c ν) (k : Fin 3) (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) : ℝ :=
  c.covariance k (t.1, u t)

theorem density_progressive (k : Fin 3) :
    IsStronglyProgressive (planarNaturalPathFiltration d.T) (H.density k) :=
  planarPathCoefficient_progressive d.T _ (c.covariance_measurable k)

theorem density_primitive (k : Fin 3)
    (t : Icc (0 : ℝ) d.T) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    d.progressivePrimitive hT.le (H.density k) t u =
      c.pathCovariance d.T hT.le k t u := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change c.covariance k
    ((scalarTimeClamp d.T hT.le s).1, u (scalarTimeClamp d.T hT.le s)) = _
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le, hs.2.trans t.2.2⟩]

theorem density_path_integrable (k : Fin 3) :
    ∀ᵐ u ∂(ν : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
      IntegrableOn (fun s => d.progressiveRealExtension hT.le
        (H.density k) s u) (Ioc 0 d.T) := by
  have hi := H.covariance_integrable k
  filter_upwards [hi.prod_left_ae] with u hu
  apply hu.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change c.covariance k (s, u (scalarTimeClamp d.T hT.le s)) =
    c.covariance k
      ((scalarTimeClamp d.T hT.le s).1, u (scalarTimeClamp d.T hT.le s))
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le, hs.2⟩]

theorem diagonal_positive (i : Fin 2) (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    0 < H.density (PlanarCoefficientField.coordinateCovarianceIndex i i) t u := by
  exact H.positive i t t.2 (u t)

include H

/-- Every original covariance primitive has an adapted, everywhere continuous
version. The diagonal versions are increasing. Only one null set is removed
per component, and the original covariance densities are unchanged. -/
theorem regular_covariances [Fact ((0 : ℝ) ≤ d.T)]
    : ∃ A : Fin 3 → Icc (0 : ℝ) d.T → C(Icc (0 : ℝ) d.T, ℝ × ℝ) → ℝ,
      (∀ k, StronglyAdapted
        (relativeCompletedFiltration (ν : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
          (planarNaturalPathFiltration d.T)) (A k)) ∧
      (∀ k u, Continuous (A k · u)) ∧ (∀ k u, A k ⊥ u = 0) ∧
      (∀ i u, Monotone (A (PlanarCoefficientField.coordinateCovarianceIndex i i) · u)) ∧
      (∀ᵐ u ∂(ν : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)), ∀ k t,
        A k t u = c.pathCovariance d.T hT.le k t u) := by
  classical
  have hh (k : Fin 3) := d.exists_regular_progressive_primitive hT.le
    (ν : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)) (planarNaturalPathFiltration d.T)
    (H.density k) (H.density_progressive k)
    (H.density_path_integrable k)
  choose A ha hc hz hm he using hh
  refine ⟨A, ha, hc, hz, ?_, ?_⟩
  · intro i
    exact hm _ (fun t u => (H.diagonal_positive i t u).le)
  · have heall := ae_all_iff.mpr he
    filter_upwards [heall] with u hu
    exact fun k t => (hu k t).trans (H.density_primitive k t u)

/-- The two diagonal conductors required by Brownian normalization are now
constructed from the law of the two coordinates. -/
theorem drivers [Fact ((0 : ℝ) ≤ d.T)]
    (P : Coordinates H) :
    ∃ L : Fin 2 → d.PositiveLocalBracketDriver hT
        (ν : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
        (relativeCompletedFiltration (ν : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
          (planarNaturalPathFiltration d.T)),
      (∀ i, (L i).driver = P.coordinate i) ∧
      (∀ i, (L i).density = H.density
        (PlanarCoefficientField.coordinateCovarianceIndex i i)) := by
  classical
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := ν
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  obtain ⟨A, ha, hc, hz, hm, he⟩ := H.regular_covariances
  have hp (k : Fin 3) : IsStronglyProgressive ℱ (H.density k) := by
    intro t
    exact (H.density_progressive k t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hs (i : Fin 2) : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t u => (P.coordinate i t u)^2 - A (PlanarCoefficientField.coordinateCovarianceIndex i i) t u) μ := by
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u => P.coordinate i t u * P.coordinate i t u -
        c.pathCovariance d.T hT.le
          (PlanarCoefficientField.coordinateCovarianceIndex i i) t u)
      _ (P.covariance_local i i)
    · intro u
      change P.coordinate i ⟨0, le_rfl, hT.le⟩ u * P.coordinate i ⟨0, le_rfl, hT.le⟩ u - _ = 0
      rw [P.coordinate_initial]
      change 0 * 0 - c.pathCovariance d.T hT.le
        (PlanarCoefficientField.coordinateCovarianceIndex i i) ⟨0, le_rfl, hT.le⟩ u = 0
      rw [c.pathCovariance_zero]
      ring
    · intro t
      exact ((P.coordinate_adapted i t).pow 2).sub (ha _ t)
    · intro u
      exact ((P.coordinate_continuous i u).pow 2).sub (hc _ u)
    · filter_upwards [he] with u hu
      intro t
      rw [hu]
      ring
  have hex (i : Fin 2) : ∃ L : d.PositiveLocalBracketDriver hT μ ℱ,
      L.driver = P.coordinate i ∧
      L.density = H.density (PlanarCoefficientField.coordinateCovarianceIndex i i) := by
    refine ⟨{
      driver := P.coordinate i
      compensator := A (PlanarCoefficientField.coordinateCovarianceIndex i i)
      density := H.density (PlanarCoefficientField.coordinateCovarianceIndex i i)
      driver_continuous := P.coordinate_continuous i
      driver_zero := P.coordinate_initial i
      compensator_adapted := ha _
      compensator_continuous := hc _
      compensator_monotone := hm i
      compensator_zero := hz _
      driver_local := P.coordinate_local i
      square_local := hs i
      density_progressive := hp _
      density_positive := H.diagonal_positive i
      density_path_integrable := H.density_path_integrable _
      compensator_actual := ?_
    }, rfl, rfl⟩
    filter_upwards [he] with u hu
    intro t
    exact (hu _ t).trans (H.density_primitive _ t u).symm
  choose L hdriver hdensity using hex
  exact ⟨L, hdriver, hdensity⟩

end
end LSV.Interval.Diffusion
