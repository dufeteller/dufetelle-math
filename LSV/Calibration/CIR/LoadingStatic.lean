/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingColumns

/-!
# CIR marginal expectations and the time-independent exponential probe
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open LSV.Interval.Clock
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {U : V5.Potential (data F)}
  {E : V5.Directions (data F)} {B : V5.Bounds U E} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}


def Y (F : V5.CIRLoading.Inputs) (t : ℝ) (z : Paths (data F).T) := (observe (data F) t z).2

theorem Y_continuous (z : Paths (data F).T) : Continuous (fun t => Y F t z) := by
  unfold Y observe
  fun_prop

theorem Y_meas (F : V5.CIRLoading.Inputs) (t : ℝ) : Measurable (Y F t) :=
  measurable_snd.comp (ContinuousMap.measurable_eval _)

theorem Y_nonneg : ∀ᵐ z ∂(S.law : Measure (Paths (data F).T)), ∀ t, 0 ≤ Y F t z :=
  S.nonexit.mono fun _ hz _ => le_of_lt (hz _)

theorem factor_integral (ht : t ∈ Icc 0 (data F).T) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (Y F t z) ∂(S.law : Measure (Paths (data F).T))) =
      ∫ z, f z.2 ∂(S.ν t : Measure (ℝ × ℝ)) := by
  have hu : Measurable (observe (data F) t) := ContinuousMap.measurable_eval _
  have hv : Measurable (fun z : ℝ × ℝ => f z.2) := hf.comp measurable_snd
  rw [← S.observe_law t ht,integral_map hu.aemeasurable hv.aestronglyMeasurable]
  rfl

def expected (F : V5.CIRLoading.Inputs) (L : ProbabilityMeasure (Paths (data F).T))
    (f : ℝ → ℝ) (t : ℝ) := ∫ z, f (Y F t z) ∂(L : Measure (Paths (data F).T))

theorem expected_continuous {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ y ≥ 0, ‖f y‖ ≤ B) :
    Continuous (expected F S.law f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun s => (hf.measurable.comp (Y_meas F s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => (Y_nonneg S).mono fun _ hz => hb _ (hz s))
    (integrable_const _) (ae_of_all _ fun z => ?_)
  exact (hf.comp (Y_continuous z)).tendsto t

theorem static (hr : 0 < r) (ht : t ∈ Icc 0 (data F).T) :
    expected F S.law (value r) t = expected F S.law (value r) 0 +
      ∫ s in Ioc 0 t, expected F S.law (reaction (params F) r) s := by
  have hh := factor_balance S hr
  have hm : Continuous (reaction (params F) r) := by
    unfold reaction value Parameters.drift
    fun_prop
  have hu : Measurable (fun w : Point => reaction (params F) r w.2.2) :=
    hm.measurable.comp (measurable_snd.comp measurable_snd)
  have he := hh.identity t ht
  rw [← ((data F).scalarModel.disintegrate S.equation.measurable S.equation.nonnegative S.equation.slices hu hh.rate).2.2 t ht] at he
  have hv : Measurable (value r) := by unfold value; fun_prop
  unfold expected
  rw [factor_integral S ht hv,factor_integral S (show (0:ℝ) ∈ Icc 0 (data F).T from ⟨le_rfl,F.pos.le⟩) hv,
    S.equation.start,sub_eq_iff_eq_add'.mp he]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu'
  exact (factor_integral S ⟨hu'.1.le,hu'.2.trans ht.2⟩ hm.measurable).symm


end Loading


end
end LSV.Calibration.CIR
