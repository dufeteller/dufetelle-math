/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationSeparation

/-!
# Vanishing covariance and concentration for the CIR sequence with a first moment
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

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}


variable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
include hi

theorem window_vanishing (hf : Regular f) (W : Compensation.Window D.T r a) :
    ∀ᵐ z ∂base D P μ, localWeight F W z * L.covariance f z = 0 := by
  obtain ⟨C,hC⟩ := hf.bound
  have hj := (localWeight_int W F).mul_bdd
    (L.covariance_meas hf.1.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ (L.covariance_bound hC))
  refine Compensation.separation hj fun u v hu hv => ?_
  refine Eq.trans ?_ (L.equation_forty_one hi hf (W.refineBy hu hv))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Compensation.square,localWeight,Compensation.Window.refineBy]
  ring

omit hi in
theorem open_dates : ∀ᵐ z ∂base D P μ, z.1 ∈ Ioo 0 D.T := by
  unfold base Fisher.occupation
  apply Measure.ae_compProd_of_ae_fst _ measurableSet_Ioo
  rw [Fisher.times,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem covariance_zero (hf : Regular f) : ∀ᵐ z ∂base D P μ, L.covariance f z = 0 := by
  filter_upwards [open_dates,ae_all_iff.mpr (fun k => ae_all_iff.mpr fun n =>
    L.window_vanishing hi hf (Compensation.Window.exhaust D.pos k n))] with z hz hw
  obtain ⟨k,n,ht,hx⟩ := Compensation.Window.cover D.pos hz z.2
  have hp : 0 < price F z := (F 0).F.q.positive _ (Ioo_subset_Ioc_self hz) _
  have hv : 0 < v D z := div_pos (D.H.positive.trans_le
    (D.H.bounds _ (Ioo_subset_Icc_self hz) z.2).1) two_pos
  have he := hw k n
  rw [localWeight,ht,hx,one_mul,one_pow,one_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_pos hp hv).ne'

theorem diagonal : L.Diagonal :=
  L.diagonal_of_vanishing (fun _ hf => L.covariance_zero hi hf)

theorem concentration : ∀ᵐ z ∂base D P μ, ∃ a : Sample, Rigidity.Admissible a.state ∧
    L.Y z = Measure.dirac a ∧ draw a = L.barycentre z ∧
      a.mean = (∫ y, y ∂L.barycentre z) ∧ sizeBiased a = L.tilted z :=
  L.point_mass hi (L.diagonal hi)

theorem calibration : ∀ᵐ z ∂base D P μ, Rigidity.Bias (L.barycentre z) (L.tilted z)
    (∫ y, y ∂L.barycentre z) :=
  L.calibrated hi (L.diagonal hi)

theorem compensation : L.Compensated :=
  (L.criterion hi).mpr (L.concentrated_of_diagonal hi (L.diagonal hi))

end Young

end FirstMoment

end
end LSV.Calibration.CIR
