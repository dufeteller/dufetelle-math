/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicRenormalizedHigherEnergyGraph
import Foundations.Analysis.InitialIntervalGraphRestriction

/-! Causal restriction of the periodic state graph in the renormalized norm. -/

open MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private noncomputable abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s

/-- Initial time restriction of the periodic parabolic graph, keeping the
spatial order and the zero initial trace. -/
noncomputable def periodicHigherInitialGraphRestriction {τ T : ℝ} (hτT : τ ≤ T) (s : ℕ) :
    X T s →L[ℝ] X τ s :=
  Analysis.zeroTraceInitialIntervalRestriction hτT (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2))

private def initialTimeInclusion {τ T : ℝ} (hτT : τ ≤ T) : C(Time τ, Time T) :=
  ⟨fun t => ⟨t.val, ⟨t.prop.1, t.prop.2.trans hτT⟩⟩, continuous_subtype_val.subtype_mk _⟩

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- The higher continuous trace restricts at every time of the shorter
interval, including the initial point and its final endpoint. -/
theorem periodicHigherContinuousTrace_initialRestriction {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (s : ℕ) (u : X T s) :
    periodicHigherContinuousTrace hτ s (periodicHigherInitialGraphRestriction hτT s u) =
      (periodicHigherContinuousTrace (hτ.trans hτT) s u).comp (initialTimeInclusion hτT) := by
  let r := periodicHigherInitialGraphRestriction hτT s u
  let hT := hτ.trans hτT
  let a := periodicHigherContinuousTrace hτ s r
  let b := periodicHigherContinuousTrace hT s u
  let i := initialTimeInclusion hτT
  have ha := periodicHigherContinuousTrace_spec hτ s r
  have hb := periodicHigherContinuousTrace_spec hT s u
  apply Analysis.eq_of_ae_eq_clamped_of_eq_initial hτ
  · change a ⟨0,left_mem_Icc.mpr hτ⟩ = b ⟨0,left_mem_Icc.mpr hT⟩
    exact ha.1.trans hb.1.symm
  · have hm : volume.restrict (Ioc 0 τ) ≤ volume.restrict (Ioc 0 T) :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
    have hv := Analysis.initialIntervalLpRestriction_ae hτT u.val.1
    filter_upwards [ha.2, ae_mono hm hb.2, hv, ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc]
      with t ha' hb' hv' ht
    have hi : i (Analysis.clampTimeInterval hτ t) = Analysis.clampTimeInterval hT t := by
      rw [Analysis.clampTimeInterval_apply_of_mem hτ (Ioc_subset_Icc_self ht),
        Analysis.clampTimeInterval_apply_of_mem hT ⟨ht.1.le, ht.2.trans hτT⟩]
      rfl
    change a (Analysis.clampTimeInterval hτ t) = b (i (Analysis.clampTimeInterval hτ t))
    rw [hi,ha',hb']
    exact congrArg (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))) hv'

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- Restricting the solution keeps the Appendix A norm contractive,
including the renormalized continuous trace term. -/
theorem periodicHigherRenormalizedGraphNorm_initialRestriction_le
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (s : ℕ) (u : X T s) :
    periodicHigherRenormalizedGraphNorm hτ s (periodicHigherInitialGraphRestriction hτT s u) ≤
      periodicHigherRenormalizedGraphNorm (hτ.trans hτT) s u := by
  let hT := hτ.trans hτT
  let r := periodicHigherInitialGraphRestriction hτT s u
  let a := periodicHigherContinuousTrace hτ s r
  let b := periodicHigherContinuousTrace hT s u
  have htrace : ‖a‖ ≤ ‖b‖ := by
    change ‖periodicHigherContinuousTrace hτ s r‖ ≤ ‖b‖
    rw [periodicHigherContinuousTrace_initialRestriction]
    exact (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun t =>
      ContinuousMap.norm_coe_le_norm b (initialTimeInclusion hτT t)
  have hv : ‖r.val.1‖ ≤ ‖u.val.1‖ := Analysis.norm_initialIntervalLpRestriction_apply_le hτT u.val.1
  have hd : ‖r.val.2‖ ≤ ‖u.val.2‖ := Analysis.norm_initialIntervalLpRestriction_apply_le hτT u.val.2
  change (4 * (2 : ℝ)^(s+2)) * (‖a‖ + ‖r.val.1‖) + ‖r.val.2‖ ≤
    (4 * (2 : ℝ)^(s+2)) * (‖b‖ + ‖u.val.1‖) + ‖u.val.2‖
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add htrace hv) (by positivity)) hd

noncomputable local instance initialPeriodicFormNorm (s : ℕ) : NormedAddCommGroup (H (s + 2) →L[ℝ] H s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s + 2)) (H s) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private noncomputable abbrev periodicHigherTimeOperator (T : ℝ) (s : ℕ)
    (A : BoundedContinuousFunction ℝ (H (s+2) →L[ℝ] H s)) :
    X T s →L[ℝ] Lp (H s) 2 (volume.restrict (Ioc 0 T)) :=
  Analysis.timeEnergyOperatorPath (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)) 0 A

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- The inverse on a shorter initial interval inherits the auxiliary
inverse estimate with the continuous trace and Section 5 scaling. -/
theorem periodicHigherInitialInverse_renormalized_bound
    {τ T B : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (s : ℕ)
    (A A' : BoundedContinuousFunction ℝ (H (s+2) →L[ℝ] H s))
    (hA : EqOn A A' (Ioc 0 τ))
    (hLT : (periodicHigherTimeOperator T s A).IsInvertible)
    (hLτ : (periodicHigherTimeOperator τ s A').IsInvertible)
    (hb : ∀ f, periodicHigherRenormalizedGraphNorm (hτ.trans hτT) s
      ((periodicHigherTimeOperator T s A).inverse f) ≤ B * ‖f‖) :
    ∀ f, periodicHigherRenormalizedGraphNorm hτ s
      ((periodicHigherTimeOperator τ s A').inverse f) ≤ B * ‖f‖ := by
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  exact Analysis.timeEnergyOperatorPath_inverse_initialInterval_bound hτT J A A' hA hLT hLτ
    (periodicHigherRenormalizedGraphNorm (hτ.trans hτT) s) (periodicHigherRenormalizedGraphNorm hτ s)
    (periodicHigherRenormalizedGraphNorm_initialRestriction_le hτ hτT s) hb

end DufetelleMath.MathematicalFinance
