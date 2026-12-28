/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixGraphComparison
import DufetelleMath.MathematicalFinance.PeriodicHigherFibreProjection

/-! Quadratic Appendix A norms on the closed periodic Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

/-- The quadratic state norm on the periodic derivative graph. -/
noncomputable def tangentAppendixClosedStateNorm (k : ℕ) (u : periodicSobolevHn 1 1 k) : ℝ :=
  Real.sqrt (∑ a : PeriodicDerivativeIndex k, ‖u.val a‖^2)

/-- The quadratic norm of the two order-`k` gradient jets. -/
noncomputable def tangentAppendixClosedGradientNorm (k : ℕ) (u : periodicSobolevHn 1 1 (k+1)) : ℝ :=
  Real.sqrt (∑ a : PeriodicDerivativeIndex k,
    (‖(periodicSobolevHnDx 1 1 k u).val a‖^2 + ‖(periodicSobolevHnDy 1 1 k u).val a‖^2))

private theorem continuous_jet_coordinate (k : ℕ) (a : PeriodicDerivativeIndex k) :
    Continuous (fun u : periodicSobolevHn 1 1 k => u.val a) :=
  (continuous_apply a).comp continuous_subtype_val

theorem continuous_tangentAppendixClosedStateNorm (k : ℕ) : Continuous (tangentAppendixClosedStateNorm k) :=
  (continuous_finsetSum _ fun a _ => (continuous_jet_coordinate k a).norm.pow 2).sqrt

theorem continuous_tangentAppendixClosedGradientNorm (k : ℕ) : Continuous (tangentAppendixClosedGradientNorm k) :=
  (continuous_finsetSum _ fun a _ =>
    (((continuous_jet_coordinate k a).comp (periodicSobolevHnDx 1 1 k).continuous).norm.pow 2).add
      (((continuous_jet_coordinate k a).comp (periodicSobolevHnDy 1 1 k).continuous).norm.pow 2)).sqrt

/-- The closed state norm agrees with the physical smooth norm. -/
theorem tangentAppendixClosedStateNorm_on_smooth (k : ℕ) (u : smoothPeriodicFunctions 1 1) :
    tangentAppendixClosedStateNorm k (smoothPeriodicHigherSobolevLinearMap 1 1 k u) =
      tangentAppendixStateNorm k u.val := by
  unfold tangentAppendixClosedStateNorm tangentAppendixStateNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have norm_eq : ‖(smoothPeriodicHigherSobolevLinearMap 1 1 k u).val a‖ =
      lpNorm (mixedPartial (a.val.1.val,a.val.2.val) u.val) 2 (rectangleMeasure 1 1) :=
    norm_periodicRectangleL2_eq_lpNorm_of_ae (smoothPeriodicHigherSobolevJet_coe 1 1 k u a)
  exact congrArg (· ^ 2) norm_eq

/-- The closed gradient norm agrees with the physical smooth norm. -/
theorem tangentAppendixClosedGradientNorm_on_smooth (k : ℕ) (u : smoothPeriodicFunctions 1 1) :
    tangentAppendixClosedGradientNorm k (smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u) =
      tangentAppendixGradientNorm k u.val := by
  let ux : smoothPeriodicFunctions 1 1 :=
    ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ 1 1 u.prop.1 u.prop.2⟩
  let uy : smoothPeriodicFunctions 1 1 :=
    ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ 1 1 u.prop.1 u.prop.2⟩
  have hx : periodicSobolevHnDx 1 1 k (smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u) =
      smoothPeriodicHigherSobolevLinearMap 1 1 k ux := periodicSobolevHnDx_on_smooth 1 1 k u
  have hy : periodicSobolevHnDy 1 1 k (smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u) =
      smoothPeriodicHigherSobolevLinearMap 1 1 k uy := periodicSobolevHnDy_on_smooth 1 1 k u
  unfold tangentAppendixClosedGradientNorm tangentAppendixGradientNorm
  rw [hx,hy]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have nx : ‖(smoothPeriodicHigherSobolevLinearMap 1 1 k ux).val a‖ =
      lpNorm (mixedPartial (a.val.1.val,a.val.2.val) (partialX u.val)) 2 (rectangleMeasure 1 1) :=
    norm_periodicRectangleL2_eq_lpNorm_of_ae (smoothPeriodicHigherSobolevJet_coe 1 1 k ux a)
  have ny : ‖(smoothPeriodicHigherSobolevLinearMap 1 1 k uy).val a‖ =
      lpNorm (mixedPartial (a.val.1.val,a.val.2.val) (partialY u.val)) 2 (rectangleMeasure 1 1) :=
    norm_periodicRectangleL2_eq_lpNorm_of_ae (smoothPeriodicHigherSobolevJet_coe 1 1 k uy a)
  rw [nx,ny,mixedPartial_partialX _ u.prop.1,mixedPartial_partialY _ u.prop.1]
  rfl

/-- The order-`k+1` graph norm satisfies the same quadratic estimate
as its smooth core. -/
theorem norm_periodicSobolevHn_succ_sq_le_tangentAppendixClosedNorms (k : ℕ)
    (u : periodicSobolevHn 1 1 (k+1)) :
    ‖u‖^2 ≤ tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)^2 +
      tangentAppendixClosedGradientNorm k u ^ 2 := by
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let A := tangentAppendixClosedStateNorm k
  let D := tangentAppendixClosedGradientNorm k
  change ‖u‖^2 ≤ A (R u)^2 + D u ^ 2
  have closed : IsClosed {v | ‖v‖^2 ≤ A (R v)^2 + D v ^ 2} :=
    isClosed_le (continuous_norm.pow 2)
      ((((continuous_tangentAppendixClosedStateNorm k).comp R.continuous).pow 2).add
        ((continuous_tangentAppendixClosedGradientNorm k).pow 2))
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (k+1)).induction_on u closed fun v => ?_
  simp only [R, A, D, periodicSobolevHnRestrict_on_smooth,
    tangentAppendixClosedStateNorm_on_smooth, tangentAppendixClosedGradientNorm_on_smooth]
  exact norm_smoothPeriodicHigherSobolevLinearMap_succ_sq_le_tangentAppendixNorms k v

/-- A closed predicate on the higher Sobolev graph that holds on smooth
zero-marginal fields holds on the kernel of the factor average. -/
theorem periodicHigherZeroMarginal_induction (k : ℕ) (p : periodicSobolevHn 1 1 k → Prop)
    (hc : IsClosed {u | p u})
    (hcore : ∀ v : smoothPeriodicFunctions 1 1, marginal 1 v.val = 0 →
      p (smoothPeriodicHigherSobolevLinearMap 1 1 k v))
    (u : periodicSobolevHn 1 1 k) (hz : periodicHigherFibreProjection k u = 0) : p u := by
  let Q := periodicHigherFibreProjection k
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 k
  have cont : Continuous (fun v => v - Q v) := continuous_id.sub Q.continuous
  have done : p (u - Q u) := by
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 k).induction_on u (hc.preimage cont) fun v => ?_
    let avg := periodicSmoothFibreAverage v
    have hz' : marginal 1 (v - avg).val = 0 := by
      funext x
      change (∫ y in Icc (0 : ℝ) 1, v.val (x,y) - avg.val (x,y)) = 0
      rw [integral_sub]
      · change marginal 1 v.val x - marginal 1 avg.val x = 0
        rw [periodicSmoothFibreAverage_marginal, sub_self]
      · exact (v.prop.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      · exact (avg.prop.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    have e : j (v - avg) = j v - Q (j v) := by
      rw [map_sub]
      rw [show Q (j v) = j avg from periodicHigherFibreProjection_on_smooth k v]
    exact e ▸ hcore (v - avg) hz'
  rwa [show Q u = 0 from hz, sub_zero] at done

private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)
private noncomputable abbrev X := PeriodicRectangleL2 1 1

/-- The diagonal weighted energy of the closed jet. Multiplication by the
weight acts separately on each derivative coordinate. -/
noncomputable def tangentAppendixClosedEnergy (k : ℕ) (w : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (u : periodicSobolevHn 1 1 k) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k, ⟪u.val a, Analysis.lpBoundedMultiplier w (u.val a)⟫_ℝ

private theorem closedEnergy_pairing_eq_integral (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u : X) :
    ⟪u, Analysis.lpBoundedMultiplier w u⟫_ℝ = ∫ z, w z * (u z)^2 ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Analysis.lpBoundedMultiplier_coe w u] with z h
  rw [h, Real.inner_apply]
  ring

/-- Continuity of the weighted quadratic form on the closed state graph. -/
theorem continuous_tangentAppendixClosedEnergy (k : ℕ) (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Continuous (tangentAppendixClosedEnergy k w) :=
  continuous_finsetSum _ fun a _ => (continuous_jet_coordinate k a).inner
    ((Analysis.lpBoundedMultiplier w : X →L[ℝ] X).continuous.comp (continuous_jet_coordinate k a))

/-- At each smooth state the closed energy equals the physical energy
when the multiplier agrees with the inverse reference density on the cell. -/
theorem tangentAppendixClosedEnergy_on_smooth (k : ℕ) (u : smoothPeriodicFunctions 1 1)
    (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) (W : ℝ × ℝ → ℝ) (hW : (w : ℝ × ℝ → ℝ) =ᵐ[μ] W) :
    tangentAppendixClosedEnergy k w (smoothPeriodicHigherSobolevLinearMap 1 1 k u) =
      tangentAppendixEnergy k W u.val := by
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 k u
  unfold tangentAppendixClosedEnergy tangentAppendixEnergy
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [closedEnergy_pairing_eq_integral]
  change _ = ∫ z, W z * (mixedPartial (a.val.1.val,a.val.2.val) u.val z)^2 ∂rectangleMeasure 1 1
  rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
  apply integral_congr_ae
  filter_upwards [smoothPeriodicHigherSobolevJet_coe 1 1 k u a, hW] with z hu hw
  change (j.val a : ℝ × ℝ → ℝ) z = _ at hu
  change w z * ((j.val a : ℝ × ℝ → ℝ) z)^2 = _
  rw [hu, hw]

/-- The weighted state comparison holds at every point of the closed
higher graph whenever the reciprocal weight is bounded above by `P`. -/
theorem tangentAppendixClosedStateNorm_sq_le_energy (k : ℕ) (u : periodicSobolevHn 1 1 k)
    (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) (P : ℝ) (hw : ∀ᵐ z ∂μ, 1 ≤ P * w z) :
    tangentAppendixClosedStateNorm k u ^ 2 ≤ P * tangentAppendixClosedEnergy k w u := by
  unfold tangentAppendixClosedStateNorm tangentAppendixClosedEnergy
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let U := u.val a
  have hU : MemLp (U : ℝ × ℝ → ℝ) 2 μ := Lp.memLp U
  have nU : ‖U‖ = lpNorm (U : ℝ × ℝ → ℝ) 2 μ := by rw [Lp.norm_def, lpNorm]
  have eU : ‖U‖^2 = ∫ z, (U z)^2 ∂μ := nU ▸ lpNorm_two_sq_eq _ hU
  rw [eU, closedEnergy_pairing_eq_integral, ← integral_const_mul]
  have huv : Integrable (fun z => w z * U z * U z) μ := by
    have H := (Lp.memLp (Analysis.lpBoundedMultiplier w U)).integrable_mul hU
    refine H.congr ?_
    filter_upwards [Analysis.lpBoundedMultiplier_coe w U] with z hz
    change (Analysis.lpBoundedMultiplier w U) z * U z = _
    rw [hz]
  have hwU : Integrable (fun z => w z * (U z)^2) μ := by
    simpa only [pow_two, mul_assoc] using huv
  have iU : Integrable (fun z => (U z)^2) μ := by
    change Integrable ((U : ℝ × ℝ → ℝ)^2) μ
    rw [pow_two]
    exact hU.integrable_mul hU
  apply integral_mono_ae iU (hwU.const_mul P)
  filter_upwards [hw] with z hz
  rw [← mul_assoc]
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _))

private abbrev unitCell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The clamped representative of the inverse conditional density on the
unit cell. -/
noncomputable def tangentAppendixClosedWeight (d : TorusLSVData) : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  unitRectangleExtension
    ⟨fun z : ↥unitCell => tangentInverseFibreDensity d z.val,
      (((d.smooth_q.continuous.comp continuous_fst).div d.sp.continuous
        fun z => (d.pp z).ne').comp continuous_subtype_val)⟩

/-- The clamped representative agrees with the physical weight on the
unit cell, almost everywhere for the derivative classes. -/
theorem tangentAppendixClosedWeight_ae (d : TorusLSVData) :
    (tangentAppendixClosedWeight d : ℝ × ℝ → ℝ) =ᵐ[μ] tangentInverseFibreDensity d := by
  have support := rectangleMeasure_ae_mem 1 1
  rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]] at support
  filter_upwards [support] with z hz
  exact unitRectangleExtension_apply _ z hz

/-- The weighted state comparison with the actual physical coefficient
holds on the closed state space. -/
theorem tangentAppendixClosedStateNorm_sq_le_physicalEnergy (k : ℕ) (u : periodicSobolevHn 1 1 k)
    (d : TorusLSVData) (P : ℝ) (hπ : ∀ z ∈ unitCell, d.p z / d.q z.1 ≤ P) :
    tangentAppendixClosedStateNorm k u ^ 2 ≤ P * tangentAppendixClosedEnergy k (tangentAppendixClosedWeight d) u := by
  refine tangentAppendixClosedStateNorm_sq_le_energy k u _ P ?_
  have support := rectangleMeasure_ae_mem 1 1
  rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]] at support
  filter_upwards [support, tangentAppendixClosedWeight_ae d] with z hz he
  rw [he]
  change 1 ≤ P * (d.q z.1 / d.p z)
  rw [← mul_div_assoc, le_div_iff₀ (d.pp z), one_mul]
  exact (div_le_iff₀ (d.q_pos z.1)).mp (hπ z hz)

end DufetelleMath.MathematicalFinance
