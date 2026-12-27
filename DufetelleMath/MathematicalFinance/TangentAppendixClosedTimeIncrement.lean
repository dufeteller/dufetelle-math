/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedIncrements
import Foundations.Analysis.TimeEnergyDifferenceQuotients

/-! Finite backward differences of higher Sobolev energies along time primitives. -/

open Filter MeasureTheory Set LSV LSV.CommonMarginal
open scoped NNReal Topology

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k

set_option maxHeartbeats 1300000 in
/-- The energy increment along the higher time primitive pairs the sum of
the two states with the integral of the weak time derivative on that step. -/
theorem tangentAppendixClosedEnergy_backward_sub_ae (s : ℕ) {T a b h : ℝ}
    (hh : 0 ≤ h) (ha : h ≤ a) (hb : b ≤ T)
    (d : ℝ → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (u : ℝ → H (s+2)) (du : ℝ → H s) (tr : ℝ → H (s+1))
    (iDu : ∀ a b, IntervalIntegrable du volume a b)
    (hu : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (u t) = ∫ r in 0..t, du r)
    (htr : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      tr t = periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) (u t)) :
    let w := fun t => tangentAppendixClosedWeight (d t)
    let E := fun t => tangentAppendixClosedEnergy (s+1) (w t) (tr t)
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      E t - E (t-h) =
        tangentAppendixClosedSourceTest (d t) s (u t + u (t-h)) (∫ r in 0..h, du (t-r)) +
          tangentAppendixClosedEnergy (s+1) (w t - w (t-h)) (tr (t-h)) := by
  intro w E
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let J : H (s+2) →L[ℝ] H s := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let shift (t : ℝ) := t-h
  have mp : MeasurePreserving shift volume volume := measurePreserving_sub_right volume h
  have Htr : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → tr t = R (u t) := (ae_restrict_iff' measurableSet_Ioc).mp htr
  have hd := Analysis.timePrimitive_backward_sub_ae J hh ha hb u du iDu hu
  have HD := (ae_restrict_iff' measurableSet_Ioc).mp hd
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [HD, Htr, mp.quasiMeasurePreserving.ae Htr] with t hd ht hprev hab
  have hcur : t ∈ Ioc 0 T := ⟨hh.trans_lt (ha.trans_lt hab.1), hab.2.trans hb⟩
  have hbefore : shift t ∈ Ioc 0 T := ⟨sub_pos.mpr (ha.trans_lt hab.1),
    (sub_le_self t hh).trans (hab.2.trans hb)⟩
  have hs : J (u t-u (t-h)) = ∫ r in 0..h, du (t-r) := hd hab
  have he := tangentAppendixClosedSourceTest_restrict_state (d t) (hx t) (hy t) s
    (u t + u (t-h)) (u t - u (t-h))
  change tangentAppendixClosedSourceTest (d t) s (u t + u (t-h)) (J (u t - u (t-h))) =
    tangentAppendixClosedMass (s+1) (w t) (R (u t + u (t-h))) (R (u t - u (t-h))) at he
  rw [hs, map_add, map_sub, ← ht hcur, ← hprev hbefore] at he
  change tangentAppendixClosedEnergy (s+1) (w t) (tr t) -
    tangentAppendixClosedEnergy (s+1) (w (t-h)) (tr (t-h)) = _
  rw [tangentAppendixClosedEnergy_sub_eq_increment_at_right, ← he]

noncomputable section

local instance timeSourceDualNorm (s : ℕ) : NormedAddCommGroup (H s →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H s) ℝ inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance timeSourceFormNorm (s : ℕ) : NormedAddCommGroup (H (s+2) →L[ℝ] H s →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s+2)) (H s →L[ℝ] ℝ) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 1300000 in
/-- The state contribution to the backward difference of the physical
energy converges in the time integral to twice the weak derivative
tested in the physical weight. -/
theorem tendsto_integral_tangentAppendixClosedSourceTest_polarized (s : ℕ) (a b : ℝ)
    (d : ℝ → TorusLSVData) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (u : Lp (H (s+2)) 2 (volume : Measure ℝ)) {du : ℝ → H s}
    (hu : MemLp du 2 volume) (mu : StronglyMeasurable du) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t in Ioc a b,
      tangentAppendixClosedSourceTest (d t) s (u t + u (t-h)) (∫ r in 0..h, du (t-r)))
      (𝓝[>] 0) (𝓝 (2 * ∫ t in Ioc a b, tangentAppendixClosedSourceTest (d t) s (u t) (du t))) := by
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let B (t : ℝ) := tangentAppendixClosedSourceForm s (tangentAppendixClosedWeight (d t))
    (tangentAppendixClosedWeightDerivative (d t) 0) (tangentAppendixClosedWeightDerivative (d t) 1)
  let A := (Ioc a b).indicator B
  have cB : Continuous B := continuous_tangentAppendixClosedPhysicalSourceForm s d hy hd
  have mA : AEStronglyMeasurable A volume :=
    (cB.stronglyMeasurable.indicator measurableSet_Ioc).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cB.continuousOn
    (s := Icc a b)
  have bound : ∀ᵐ t ∂volume, ‖A t‖ ≤ (Real.toNNReal C : ℝ) := ae_of_all _ fun t => by
    by_cases ht : t ∈ Ioc a b
    · change ‖(Ioc a b).indicator B t‖ ≤ _
      rw [indicator_of_mem ht]
      exact (hC t (Ioc_subset_Icc_self ht)).trans (Real.le_coe_toNNReal C)
    · change ‖(Ioc a b).indicator B t‖ ≤ _
      rw [indicator_of_notMem ht, norm_zero]
      exact NNReal.coe_nonneg _
  have hlim := Analysis.tendsto_integral_backward_average_pairing_polarized A mA C.toNNReal bound u hu mu
  have eq (U : ℝ → H (s+2)) (f : ℝ → H s) :
      (∫ t : ℝ, A t (U t) (f t)) =
        ∫ t in Ioc a b, tangentAppendixClosedSourceTest (d t) s (U t) (f t) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht : t ∈ Ioc a b
    · simp only [A, indicator_of_mem ht]
      exact tangentAppendixClosedSourceForm_apply (d t) s (U t) (f t)
    · simp [A, indicator_of_notMem ht]
  rw [eq] at hlim
  refine hlim.congr fun h => ?_
  rw [eq]

private theorem continuous_curried_pairing {V W Y : Type*}
    [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Y]
    (Q : W × Y → ℝ) (cQ : Continuous Q) (w : V → W) (u : V → Y)
    (cw : Continuous w) (cu : Continuous u) :
    Continuous (fun t => Q (w t, u t)) :=
  cQ.comp' (cw.prodMk cu)

private theorem continuous_closed_energy_path (k : ℕ)
    (w : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ) (tr : ℝ → H k)
    (cw : Continuous w) (ctr : Continuous tr) :
    Continuous (fun t => tangentAppendixClosedEnergy k (w t) (tr t)) :=
  continuous_curried_pairing
    (fun p : BoundedContinuousFunction (ℝ × ℝ) ℝ × H k => tangentAppendixClosedEnergy k p.1 p.2)
    (continuous_tangentAppendixClosedEnergy_joint k) w tr cw ctr

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The higher weighted energy increment on an interior time interval
is the integral of the weak derivative tested in the physical weight
and the quadratic term from the derivative of that weight. -/
theorem tangentAppendixClosedEnergy_interval_identity (s : ℕ) {T a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (d : ℝ → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => tangentAppendixClosedWeight (d r)) (dw t) t)
    (C : ℝ) (hC : ∀ t ∈ Ioo 0 T, ‖dw t‖ ≤ C)
    (u : Lp (H (s+2)) 2 (volume : Measure ℝ)) {du : ℝ → H s} (hDu : MemLp du 2 volume)
    (mDu : StronglyMeasurable du) (tr : ℝ → H (s+1)) (ctr : Continuous tr)
    (hu : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (u t) = ∫ r in 0..t, du r)
    (htr : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      tr t = periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) (u t)) :
    let E := fun t => tangentAppendixClosedEnergy (s+1) (tangentAppendixClosedWeight (d t)) (tr t)
    E b - E a =
      2 * (∫ t in Ioc a b, tangentAppendixClosedSourceTest (d t) s (u t) (du t)) +
        ∫ t in Ioc a b, tangentAppendixClosedEnergy (s+1) (dw t) (tr t) := by
  intro E
  let w := fun t => tangentAppendixClosedWeight (d t)
  let μ := volume.restrict (Ioc a b)
  let Q := fun p : BoundedContinuousFunction (ℝ × ℝ) ℝ × H (s+1) =>
    tangentAppendixClosedEnergy (s+1) p.1 p.2
  have cw : Continuous w := continuous_tangentAppendixClosedWeight d hy hd
  have cE : Continuous E := continuous_closed_energy_path (s+1) w tr cw ctr
  let S (h t : ℝ) := tangentAppendixClosedSourceTest (d t) s (u t + u (t-h)) (∫ r in 0..h, du (t-r))
  let W (h t : ℝ) := Q (w t - w (t-h), tr (t-h))
  have lE := Analysis.tendsto_integral_backward_difference_of_continuous E cE a b
  have lS := tendsto_integral_tangentAppendixClosedSourceTest_polarized s a b d hy hd u hDu mDu
  have lW := tendsto_integral_tangentAppendixClosedEnergy_weight_difference (s+1) ha hb w dw cw hw C hC tr ctr
  have lSW := lS.add lW
  refine tendsto_nhds_unique lE (lSW.congr' ?_)
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < a :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds ha))
  have iDu (x y : ℝ) : IntervalIntegrable du volume x y :=
    ⟨(hDu.mono_measure Measure.restrict_le_self).integrable (by norm_num),
      (hDu.mono_measure Measure.restrict_le_self).integrable (by norm_num)⟩
  filter_upwards [hs] with h hh
  have he : ∀ᵐ t ∂μ, E t - E (t-h) = S h t + W h t :=
    tangentAppendixClosedEnergy_backward_sub_ae s hh.1.le hh.2.le hb.le d hx hy u du tr iDu hu htr
  have cShift : Continuous (fun t : ℝ => t-h) := by fun_prop
  have cW : Continuous (W h) := continuous_closed_energy_path (s+1)
    (fun t => w t - w (t-h)) (fun t => tr (t-h)) (cw.sub (cw.comp' cShift)) (ctr.comp' cShift)
  have iW : Integrable (W h) μ := cW.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have cDiff : Continuous (fun t => E t-E (t-h)) := cE.sub (cE.comp' cShift)
  have iE : Integrable (fun t => E t-E (t-h)) μ := cDiff.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eS : (fun t => E t - E (t-h) - W h t) =ᵐ[μ] S h := he.mono fun t ht => by
    change E t - E (t-h) - W h t = S h t
    rw [ht, add_sub_cancel_right]
  have iS : Integrable (S h) μ := (iE.sub iW).congr eS
  change h⁻¹ * (∫ t, S h t ∂μ) + h⁻¹ * (∫ t, W h t ∂μ) =
    h⁻¹ * ∫ t in a..b, E t - E (t-h)
  rw [intervalIntegral.integral_of_le hab]
  have equal := integral_congr_ae he
  rw [integral_add iS iW] at equal
  change _ = h⁻¹ * ∫ t, E t - E (t-h) ∂μ
  rw [equal, mul_add]

end

end DufetelleMath.MathematicalFinance
