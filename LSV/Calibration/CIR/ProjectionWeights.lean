/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionWeak

/-!
# Bounded price coefficients in the projected equation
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
  {C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open LSV.Interval (Balance DominatedLimit Point point measurable_point)
open Tensor (Regular generator)
open Young (R S draw)
variable {u f : ℝ → ℝ}

namespace Projection


def v (D : Market) (z : ℝ × ℝ) := D.a z/2
def b (D : Market) (P : Parameters) (z : ℝ × ℝ) := D.ρ z*P.σ*√(D.a z)

theorem v_meas (D : Market) : Measurable (v D) := D.H.measurable.div_const _
theorem b_meas (D : Market) (P : Parameters) : Measurable (b D P) :=
  (D.measurable.mul_const _).mul D.H.measurable.sqrt

theorem v_bound (D : Market) {z : ℝ × ℝ} (hz : z.1 ∈ Icc 0 D.T) :
    ‖v D z‖ ≤ D.H.hi/2 := by
  obtain ⟨hl,hh⟩ := D.H.bounds _ hz z.2
  rw [v,Real.norm_of_nonneg (div_nonneg (D.H.positive.le.trans hl) two_pos.le)]
  exact div_le_div_of_nonneg_right hh two_pos.le

theorem b_bound (D : Market) (P : Parameters) {z : ℝ × ℝ} (hz : z.1 ∈ Icc 0 D.T) :
    ‖b D P z‖ ≤ 1*‖P.σ‖*√D.H.hi := by
  have he : ‖D.ρ z‖ ≤ 1 := (D.bound _ hz z.2).trans D.strict.le
  rw [b,norm_mul,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (Real.sqrt_le_sqrt (D.H.bounds _ hz z.2).2) (sqrt_nonneg _) (by positivity)

def wu (u : ℝ → ℝ) (z : ℝ × ℝ) := u z.2
def wv (D : Market) (u : ℝ → ℝ) (z : ℝ × ℝ) :=
  (deriv (deriv u) z.2 - deriv u z.2)*v D z
def wb (D : Market) (P : Parameters) (u : ℝ → ℝ) (z : ℝ × ℝ) :=
  deriv u z.2*b D P z

theorem wu_int (hu : Regular u) : Integrable (wu u) (base D P μ) := by
  obtain ⟨A,hA⟩ := hu.bound
  exact Integrable.of_bound (hu.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    A (ae_of_all _ fun z => hA z.2)

theorem wv_int (hu : Regular u) : Integrable (wv D u) (base D P μ) :=
  ((wu_int hu.slope.slope).sub (wu_int hu.slope)).mul_bdd (v_meas _).aestronglyMeasurable
    (Step.dates.mono (fun _ hz => v_bound _ (Ioc_subset_Icc_self hz)))

theorem wb_int (hu : Regular u) : Integrable (wb D P u) (base D P μ) :=
  (wu_int hu.slope).mul_bdd (b_meas _ _).aestronglyMeasurable
    (Step.dates.mono (fun _ hz => b_bound _ _ (Ioc_subset_Icc_self hz)))

theorem column_eq (D : Market) (P : Parameters) (u f : ℝ → ℝ) (z : ℝ × ℝ)
    (a : Sample) (ha : Rigidity.Admissible a.state) :
    column D P u f z a =
      wu u z * R (reaction P f) a + wv D u z * S f a + wb D P u z * mixed (deriv f) a := by
  rw [column,cross_eq _ _ _ _ _ ha]
  unfold wu wv wb v b diffusion
  ring

end Projection

end FirstMoment

end
end LSV.Calibration.CIR
