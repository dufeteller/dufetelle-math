/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakSolution
import LSV.Calibration.CIR.FactorSpeed

/-!
# Expected static Laplace probes on a selected path law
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

open V5 (along Signal state_adapted along_measurable)

open FactorProbe HestonPreparation
variable {h} {r s t : ℝ}
namespace WeakSolution
variable (W : h.WeakSolution L)


def Y (D : Market) (t : ℝ) (z : Paths D.T) := (observe D t z).2

theorem Y_continuous (z : Paths D.T) : Continuous (fun t => Y D t z) := by
  unfold Y observe
  fun_prop

theorem Y_meas (D : Market) (t : ℝ) : Measurable (Y D t) :=
  measurable_snd.comp (ContinuousMap.measurable_eval _)

include W in
theorem Y_nonneg : ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ t, 0 ≤ Y D t z :=
  W.nonnegative.mono fun _ hz _ => hz _

include W in
theorem factor_integral (ht : t ∈ Icc 0 D.T) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (Y D t z) ∂(L : Measure (Paths D.T))) =
      ∫ z, f z.2 ∂(h.ν t : Measure (ℝ × ℝ)) := by
  have he : (L : Measure (Paths D.T)).map (observe D t) = (h.ν t : Measure (ℝ × ℝ)) := by
    unfold observe
    rw [W.law.marginal,scalarTimeClamp_value _ _ _ ht]
  have hu : Measurable (observe D t) := ContinuousMap.measurable_eval _
  have hv : Measurable (fun z : ℝ × ℝ => f z.2) := hf.comp measurable_snd
  rw [← he,integral_map hu.aemeasurable hv.aestronglyMeasurable]
  rfl

def expected (D : Market) (L : ProbabilityMeasure (Paths D.T)) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ z, f (Y D t z) ∂(L : Measure (Paths D.T))

include W in
theorem expected_continuous {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ y ≥ 0, ‖f y‖ ≤ B) :
    Continuous (expected D L f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun s => (hf.measurable.comp (Y_meas D s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => W.Y_nonneg.mono fun _ hz => hb _ (hz s))
    (integrable_const _) (ae_of_all _ fun z => ?_)
  exact (hf.comp (Y_continuous z)).tendsto t

include W in
theorem static (hφ : V5.Tests.Core φ) (hr : 0 < r) (ht : t ∈ Icc 0 D.T) :
    expected D L (value r) t = expected D L (value r) 0 +
      ∫ s in Ioc 0 t, expected D L (reaction P r) s := by
  have hh := h.factor_balance hφ hr
  have hm : Continuous (reaction P r) := by
    unfold reaction value Parameters.drift
    fun_prop
  have hu : Measurable (fun w : Point => reaction P r w.2.2) :=
    hm.measurable.comp (measurable_snd.comp measurable_snd)
  have he := hh.identity t ht
  rw [← ((D.model P).disintegrate h.measurable h.nonnegative h.slices hu hh.rate).2.2 t ht] at he
  have hv : Measurable (value r) := by unfold value; fun_prop
  unfold expected
  rw [W.factor_integral ht hv,W.factor_integral (show (0:ℝ) ∈ Icc 0 D.T from ⟨le_rfl,D.pos.le⟩) hv,
    h.start,sub_eq_iff_eq_add'.mp he]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu'
  exact (W.factor_integral ⟨hu'.1.le,hu'.2.trans ht.2⟩ hm.measurable).symm

end WeakSolution
end Limit

end Sequence

end
end LSV.Calibration.CIR
