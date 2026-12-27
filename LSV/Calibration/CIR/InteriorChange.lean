/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorRemoval

/-!
# Reduction to local absolute continuity in constant factor diffusion coordinates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

open InteriorDensity (Cell slab target)


abbrev occupation := InteriorDensity.law D.T L.dateKernel

theorem occupation_eq : L.occupation = L.timesJoint := by
  rw [occupation,InteriorDensity.law,
    show Compensation.times D.T = (D.model P).clock from Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem occupation_mem : ∀ᵐ w ∂L.occupation, w.1 ∈ Ioc 0 D.T ∧ 0 < w.2.2 := by
  rw [L.occupation_eq,← L.point_map]
  exact ae_map_iff measurable_point.aemeasurable (by measurability) |>.mpr
    (L.in_clock.and L.supported)

theorem cylinder_ac (h : L.occupation ≪ (volume : Measure Point)) :
    L.spaceTime ≪ (D.model P).cylinder := by
  have he : L.occupation ≪ (D.model P).clock.prod (D.model P).plane := by
    let B := Icc (0:ℝ) D.T ×ˢ (D.model P).band
    have hh : ∀ᵐ p ∂L.occupation, p ∈ B := L.occupation_mem.mono fun _ hz =>
      ⟨Ioc_subset_Icc_self hz.1,trivial,hz.2⟩
    rw [Model.plane_eq,Model.clock,Measure.prod_restrict]
    exact (Measure.restrict_eq_self_of_ae_mem hh) ▸
      (show L.occupation.restrict B ≪ (volume : Measure Point).restrict B from h.restrict _)
  rw [L.occupation_eq,← Young.map_volume] at he
  have ha := he.map measurable_cylinderPoint
  rw [Measure.map_map measurable_cylinderPoint measurable_point,
    show cylinderPoint ∘ LSV.Interval.point = id from rfl,Measure.map_id] at ha
  exact ha

def coordinate (P : Parameters) (y : ℝ) := 2*√y/P.σ
def view (P : Parameters) (p : Cell) := (p.1,coordinate P p.2)
theorem view_cont (P : Parameters) : Continuous (view P) := by
  unfold view coordinate
  fun_prop

theorem view_diff (P : Parameters) : DifferentiableOn ℝ (InteriorDensity.lift (view P))
    {w : Point | 0 < w.2.2} := by
  intro w hw
  have hp : w.2.2 ≠ 0 := (show 0 < w.2.2 from hw).ne'
  apply DifferentiableAt.differentiableWithinAt
  unfold InteriorDensity.lift view coordinate
  fun_prop (disch := assumption)

theorem remove_weights {w : ℕ → Point → ℝ} (hw : ∀ n, Measurable (w n))
    (hc : ∀ᵐ p ∂L.occupation, ∃ n, 0 < w n p)
    (ht : ∀ n, target D.T L.dateKernel (w n) (view P) ≪ (volume : Measure Point)) :
    L.spaceTime ≪ (D.model P).cylinder :=
  L.cylinder_ac (InteriorDensity.coordinates (view_cont P).measurable
    (L.occupation_mem.mono fun _ hz => hz.2) (view_diff P)
    (InteriorDensity.remove (view_cont P).measurable hw hc ht))

end Young

end FirstMoment

end
end LSV.Calibration.CIR
