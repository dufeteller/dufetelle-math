/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PathOccupation

/-!
# Auxiliary strictly positive variances off the set occupied by the paths
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

def bandField (h : F.Limit) : PlanarCoefficientField where
  drift i := h.field.drift i ∘ (D.data P).anchored
  covariance k := h.field.covariance k ∘ (D.data P).anchored
  drift_measurable i := (h.field.drift_measurable i).comp (D.data P).anchored_measurable
  covariance_measurable k := (h.field.covariance_measurable k).comp (D.data P).anchored_measurable

theorem band_generator (f : ℝ × ℝ → ℝ) {w : Point} (hw : w.2.2 ∈ (D.data P).I) :
    h.bandField.generator f w = h.field.generator f w := by
  rw [PlanarCoefficientField.generator_formula,PlanarCoefficientField.generator_formula]
  simp only [bandField,Function.comp_apply,(D.data P).anchored_eq hw]

theorem band_positive (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 D.T) (z : ℝ × ℝ) :
    0 < h.bandField.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) (t,z) := by
  let w := (D.data P).anchored (t,z)
  have hw : w ∈ (D.data P).domain := (D.data P).anchored_mem (w := (t,z)) ht
  fin_cases i
  · exact Physical.variance_pos D h.p (z := cylinderPoint w) hw.1 hw.2
  exact sq_pos_of_pos ((D.data P).eta_pos _ hw.1 _ _ hw.2)

namespace PathLaw
variable {h} (W₀ : h.PathLaw L)

include W₀

theorem occupation_eq :
    timeOccupation (d := pathHorizon D.T) D.pos L = (D.model P).occupation h.p := by
  exact (planarPathOccupation_eq_map D.T D.pos.le L).trans W₀.occupation

theorem compact_integrable (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (h.field.generator g) (timeOccupation (d := pathHorizon D.T) D.pos L) := by
  let f : smoothCompactTests := ⟨g,hg,hc⟩
  rw [W₀.occupation_eq]
  exact (h.action_integrable f).congr (ae_of_all _ fun w => (h.generator_eq f w).symm)

theorem band_martingales
    (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Martingale (h.bandField.pathGeneratorCompensated g D.T D.pos.le)
      (planarNaturalPathFiltration D.T) (L : Measure _) := by
  apply martingale_version (W₀.martingale ⟨g,hg,hc⟩)
  · exact fun t => planarPathPast_stronglyMeasurable_of_measurable t _
      (h.bandField.pathGeneratorCompensated_measurable _ hg _ _ t)
      (h.bandField.pathGeneratorCompensated_past g _ _ t)
  intro t
  filter_upwards [W₀.positive_ae] with z hz
  unfold PlanarCoefficientField.pathGeneratorCompensated
  congr 1
  apply integral_congr_ae
  have hs : volume.restrict (Ioc 0 t.val) ≤ (D.model P).clock :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2)) le_rfl
  filter_upwards [ae_mono hs hz] with s hpos
  exact (h.band_generator g (w := (s,z (scalarTimeClamp D.T D.pos.le s))) hpos).symm

theorem diffusion :
    Diffusion (pathHorizon D.T) D.pos h.bandField L := by
  have ha {g : Point → ℝ} (hi : Integrable g ((D.model P).occupation h.p)) :
      Integrable (g ∘ (D.data P).anchored) (timeOccupation (d := pathHorizon D.T) D.pos L) := by
    rw [W₀.occupation_eq]
    exact hi.congr (((D.model P).occupation_domain h.p).mono fun _ hz => by
      rw [Function.comp_apply,(D.data P).anchored_eq hz.2])
  obtain ⟨hv,hb,he,hm⟩ := h.characteristics
  refine ⟨W₀.band_martingales,?_,?_,?_,h.band_positive⟩
  · intro g hg hc
    apply (W₀.compact_integrable g hg hc).congr
    rw [W₀.occupation_eq]
    exact ((D.model P).occupation_domain h.p).mono fun _ hw => (h.band_generator g hw.2).symm
  · intro i
    fin_cases i
    · exact ha (hv.neg.div_const 2)
    exact ha hb
  intro i
  fin_cases i
  · exact ha hv
  · exact ha hm
  exact ha he

end PathLaw

end Limit

end Sequence

end
end LSV.Calibration.CIR
