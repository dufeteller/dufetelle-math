/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPricePath

/-! Continuity of the opposite exponential factors and of the
observation of the undifferentiated state. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

variable {ι : Type*} [TopologicalSpace ι]

theorem continuous_of_tilt_bound {E : Type*} [NormedAddCommGroup E]
    {α : ι → ℝ} (h : Continuous α) {f : ι → E} {C : ℝ}
    (hb : ∀ t u, ‖f t-f u‖ ≤ |α t-α u| * C) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := ((h.continuousAt (x := u)).tendsto.sub_const (α u)).abs.mul_const C
  rw [sub_self,abs_zero,zero_mul] at ht
  exact squeeze_zero (fun t => norm_nonneg _) (fun t => hb t u) ht

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  {α : ι → ℝ} (ha : ∀ t, 0 ≤ α t) (hb : ∀ t, α t ≤ rate/4)

theorem continuous_cirMovingRankObservation (h : Continuous α) :
    Continuous (fun t => cirMovingRankObservation hν hr j heavy (α t) (ha t)) :=
  continuous_of_tilt_bound h (fun t u =>
    norm_cirMovingRankObservation_sub_le hν hr j heavy _ _ (ha t) (ha u))

theorem continuous_cirMovingRankSection (h : Continuous α) :
    Continuous (fun t => cirMovingRankSection hν hr j heavy (α t)
      ((hb t).trans_lt (by linarith))) :=
  continuous_of_tilt_bound h (fun t u =>
    norm_cirMovingRankSection_sub_le hν hr j heavy (hb t) (hb u))

theorem continuous_cirMovingInverseRankSection (h : Continuous α) :
    Continuous (fun t => cirMovingInverseRankSection hν hr j heavy (α t) (hb t)) :=
  continuous_of_tilt_bound h (fun t u =>
    norm_cirMovingInverseRankSection_sub_le hν hr j heavy (hb t) (hb u))

open private damp contDiff_damp norm_damp_le from
  DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel

variable [FirstCountableTopology ι]
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μe : Type)

theorem continuous_cirMovingStateMoment_apply (h : Continuous α) {v : ι → H} (hv : Continuous v) :
    Continuous (fun t => cirMovingStateMoment hν hr j heavy (α t) (ha t) (v t)) := by
  let P := cirPivotFactorPairing hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1
  refine P.continuous.comp (continuous_boundedRealLpMultiplier_apply_ae (μ := μe)
    (b := fun t (z : ℝ × ℝ) => damp (α t) z.2)
    (fun t => ((contDiff_damp (α t)).continuous.measurable.comp measurable_snd).aestronglyMeasurable)
    (fun t => norm_damp_le hν j heavy (α t) (ha t)) ?_ hv)
  exact ae_of_all _ fun z => ((h.neg.div_const 2).mul continuous_const).rexp

end DufetelleMath.MathematicalFinance
