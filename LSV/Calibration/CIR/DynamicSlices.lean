/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TensorBalance

/-!
# Writing the tested joint equation in terms of conditional CIR fibres
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open Tensor (lift generator observable Regular)
open LSV.Interval (Point sliceAverage)
variable {u : ℝ → ℝ} {t : ℝ}


def traceMass (u : ℝ → ℝ) := sliceAverage U.h.ν (observable u P.ν n)
def traceRate (u : ℝ → ℝ) := sliceAverage U.h.ν (generator D P U.h.p u (lift P.ν n))

theorem temporal (hu : Regular u) :
    AbsolutelyContinuousOnInterval (U.traceMass n u) 0 D.T ∧
    ∀ᵐ t ∂Fisher.times D.T,
      Integrable (fun z => generator D P U.h.p u (lift P.ν n) (t,z))
        (U.h.ν t : Measure (ℝ × ℝ)) ∧
      HasDerivAt (U.traceMass n u) (U.traceRate n u t) t := by
  rw [show Fisher.times D.T = (D.model P).clock from Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact Tensor.temporal U.h U.core hu n

theorem tested_slice (ht : t ∈ Ioc 0 D.T)
    (hs : (U.h.ν t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw U.h.p t)
    {A : Point → ℝ} (hi : Integrable (fun z => A (t,z)) (U.h.ν t : Measure (ℝ × ℝ))) :
    sliceAverage U.h.ν A t = ∫ x, U.F.q.q (t,x) *
      ∫ y, A (t,x,y)*U.h.conditional ((t,x),y) ∂ray := by
  have hp := Model.slice_measurable U.h.measurable t
  have hn (z) : 0 ≤ Model.slice U.h.p t z := U.h.nonnegative _
  rw [hs,Model.sliceLaw,integrable_withDensity_iff_integrable_smul₀' hp.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hi
  rw [sliceAverage,hs,Model.sliceLaw,
    integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hn)]
  rw [integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [Model.slice,Sequence.Limit.conditional]
  field_simp [(U.F.q.positive _ ht x).ne']

theorem trace_mass (hu : Regular u) :
    ∀ᵐ t ∂Fisher.times D.T, U.traceMass n u t =
      ∫ x, u x*U.densityMass n (t,x) := by
  have hs := U.h.slices
  rw [show (D.model P).clock = Fisher.times D.T from (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm] at hs
  filter_upwards [hs,ae_restrict_mem measurableSet_Ioc] with t ht he
  have hi := (Tensor.balance U.h U.core hu n).endpoint t (Ioc_subset_Icc_self he)
  rw [traceMass,U.tested_slice he ht hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [densityMass,layer]
  rw [mul_left_comm (u x),← integral_const_mul (u x)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  unfold observable
  rw [(Tensor.agree P.ν n (le_of_lt hy)).eq_of_nhds]
  ring

end Quadratic.Construction
end
end LSV.Calibration.CIR
