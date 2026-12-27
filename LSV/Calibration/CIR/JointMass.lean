/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointEquation

/-!
# Integrability of the price and mixed weights under the limiting space-time law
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


theorem conditional_mean : ∀ᵐ z ∂base D P μ, (∫ y, y ∂L.barycentre z) = L.M hi z :=
  (L.point_ae hi).mono fun _ hz => hz.2.2.1.symm

set_option maxHeartbeats 130000 in
theorem weighted_integral {m : Site → ℝ} (hm : Measurable m)
    (hp : ∀ z, 0 < m z) (hg : Integrable (fun z => L.M hi z / m z) (base D P μ)) :
    Integrable (fun w : Cylinder => w.2 / m w.1) L.spaceTime := by
  have ha := L.supported
  rw [← L.barycentre_eq] at ha ⊢
  have mm : Measurable (fun w : Cylinder => w.2 / m w.1) := measurable_snd.div (hm.comp measurable_fst)
  refine (Measure.integrable_compProd_iff mm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [L.conditional_int hi] with z hz
    exact hz.div_const (m z)
  refine hg.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd ha,L.conditional_mean hi] with z hz he
  rw [← he,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hz] with y hy
  exact (Real.norm_of_nonneg (div_nonneg hy.le (hp _).le)).symm

def share (w : Cylinder) := w.2 / L.M hi w.1
def mixedShare (w : Cylinder) := w.2 / √(L.M hi w.1)

theorem share_int : Integrable (L.share hi) L.spaceTime := by
  refine L.weighted_integral hi (L.M_meas hi) (L.M_pos hi) ?_
  exact (integrable_const (1:ℝ)).congr (ae_of_all _ fun z => (div_self (L.M_pos hi z).ne').symm)

theorem mixedShare_int : Integrable (L.mixedShare hi) L.spaceTime := by
  refine L.weighted_integral hi (L.M_meas hi).sqrt (fun z => sqrt_pos_of_pos (L.M_pos hi z)) ?_
  refine ((integrable_const (1:ℝ)).fun_add (L.M_int hi)).mono'
    ((L.M_meas hi).div (L.M_meas hi).sqrt).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hp := L.M_pos hi z
  have hs := sqrt_pos_of_pos hp
  rw [show L.M hi z / √(L.M hi z) = √(L.M hi z) by
    rw [div_eq_iff hs.ne',← sq,sq_sqrt hp.le],Real.norm_of_nonneg hs.le]
  nlinarith [sq_sqrt hp.le,sq_nonneg (√(L.M hi z)-1)]

theorem in_clock : ∀ᵐ w ∂L.spaceTime, w.1.1 ∈ Ioc 0 D.T := by
  rw [← L.barycentre_eq]
  exact Measure.ae_compProd_of_ae_fst _ (measurable_fst measurableSet_Ioc) Step.dates

end Young

end FirstMoment

end
end LSV.Calibration.CIR
