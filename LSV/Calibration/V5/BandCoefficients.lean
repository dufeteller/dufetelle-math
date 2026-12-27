/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PathConfinement
import LSV.Interval.BandCoefficients

/-!
# Positive coordinate variances on the canonical space
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)

namespace Data
variable (d : Data)

def anchored (w : Point) : Point :=
  by
    classical
    exact if w.2.2 ∈ d.I then w else (w.1,w.2.1,d.left)

theorem anchored_measurable : Measurable d.anchored := by
  classical
  exact measurable_id.ite ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const))

theorem anchored_eq {w : Point} (hw : w.2.2 ∈ d.I) : d.anchored w = w := by
  simp [anchored,hw]

theorem anchored_mem {w : Point} (ht : w.1 ∈ Icc 0 d.T) : d.anchored w ∈ d.domain := by
  unfold anchored
  split
  · exact ⟨ht,by assumption⟩
  exact ⟨ht,d.segment (left_mem_Icc.mpr d.lt.le)⟩

end Data

namespace Equation
variable (h : Equation H B μ Q p C)

def bandField (h : Equation H B μ Q p C) : PlanarCoefficientField where
  drift i := h.field.drift i ∘ d.anchored
  covariance k := h.field.covariance k ∘ d.anchored
  drift_measurable i := (h.field.drift_measurable i).comp d.anchored_measurable
  covariance_measurable k := (h.field.covariance_measurable k).comp d.anchored_measurable

theorem band_generator (f : ℝ × ℝ → ℝ) {w : Point} (hw : w.2.2 ∈ d.I) :
    h.bandField.generator f w = h.field.generator f w := by
  rw [PlanarCoefficientField.generator_formula,PlanarCoefficientField.generator_formula]
  simp only [bandField,Function.comp_apply,d.anchored_eq hw]

theorem band_positive (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 d.T) (z : ℝ × ℝ) :
    0 < h.bandField.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) (t,z) := by
  let w := d.anchored (t,z)
  have hw : w ∈ d.domain := d.anchored_mem (w := (t,z)) ht
  fin_cases i
  · exact d.effective_positive H p (z := cylinderPoint w) hw
  exact sq_pos_of_pos (d.eta_pos _ hw.1 _ _ hw.2)

namespace PathLaw
variable {h} (W₀ : h.PathLaw L)

include W₀

theorem occupation_eq :
    timeOccupation (d := pathHorizon d.T) d.T_pos L = d.scalarModel.occupation p := by
  exact (planarPathOccupation_eq_map d.T d.T_pos.le L).trans W₀.occupation

theorem compact_integrable (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (h.field.generator φ) (timeOccupation (d := pathHorizon d.T) d.T_pos L) := by
  let f : smoothCompactTests := ⟨φ,hφ,hc⟩
  rw [W₀.occupation_eq]
  exact (h.products f).1.congr (ae_of_all _ fun w => (h.generator_eq f w).symm)

theorem band_martingales [IsFiniteMeasure (d.scalarModel.occupation p)] (hμ : P.Initial μ)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Martingale (h.bandField.pathGeneratorCompensated φ d.T d.T_pos.le)
      (planarNaturalPathFiltration d.T) (L : Measure _) := by
  apply martingale_version (W₀.martingale ⟨φ,hφ,hc⟩)
  · exact fun t => planarPathPast_stronglyMeasurable_of_measurable t _
      (h.bandField.pathGeneratorCompensated_measurable _ hφ _ _ t)
      (h.bandField.pathGeneratorCompensated_past φ _ _ t)
  intro t
  filter_upwards [W₀.nonexit hμ] with z hz
  unfold PlanarCoefficientField.pathGeneratorCompensated
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s =>
    (h.band_generator φ (w := (s,z (scalarTimeClamp d.T d.T_pos.le s))) (hz _)).symm

theorem diffusion [IsFiniteMeasure (d.scalarModel.occupation p)] (hμ : P.Initial μ) :
    Diffusion (pathHorizon d.T) d.T_pos h.bandField L := by
  have ha {g : Point → ℝ} (hi : Integrable g (d.scalarModel.occupation p)) :
      Integrable (g ∘ d.anchored) (timeOccupation (d := pathHorizon d.T) d.T_pos L) := by
    rw [W₀.occupation_eq]
    exact hi.congr ((d.scalarModel.occupation_domain p).mono fun _ hz => by
      rw [Function.comp_apply,d.anchored_eq hz.2])
  obtain ⟨hv,hb,he,hm⟩ := h.coefficients
  refine ⟨W₀.band_martingales hμ,?_,?_,?_,h.band_positive⟩
  · intro φ hφ hc
    apply (W₀.compact_integrable φ hφ hc).congr
    rw [W₀.occupation_eq]
    exact (d.scalarModel.occupation_domain p).mono fun _ hw => (h.band_generator φ hw.2).symm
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
end Equation
end
end LSV.Calibration.V5
