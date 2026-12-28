/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Foundations.Analysis.TimeEnergyOperator

/-! Continuous representatives of the second-order periodic Sobolev graph on
the unit cell. -/

open Set MeasureTheory LSV LSV.CommonMarginal
open scoped ContDiff ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

open intervalIntegral in
/-- On the unit interval the absolute value of a continuously
differentiable field is controlled by its integral and that of its derivative. -/
private theorem norm_le_integral_norm_add_integral_norm_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖f x‖ ≤ (∫ t in (0 : ℝ)..1, ‖f t‖) + (∫ t in (0 : ℝ)..1, ‖deriv f t‖) := by
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hf.continuous.norm.continuousOn
  have havg : ‖f y‖ ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ := by
    have hc : ‖f y‖ = ∫ _ in (0 : ℝ)..1, ‖f y‖ := by simp
    rw [hc]
    exact integral_mono_on zero_le_one (intervalIntegrable_const (c := ‖f y‖))
      (hf.continuous.norm.intervalIntegrable _ _) fun t ht => hmin ht
  have cd : Continuous (fun t => ‖deriv f t‖) := (hf.continuous_deriv le_rfl).norm
  have hvariation {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      ‖f b - f a‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv f t‖ := by
    have hlocal := norm_sub_le_integral_of_norm_deriv_le_of_le (f := f) hab
      hf.continuous.continuousOn (hf.differentiable one_ne_zero).differentiableOn
      (B := fun t => ‖deriv f t‖) (ae_of_all _ fun _ _ => le_rfl) (cd.intervalIntegrable a b)
    have hglobal := integral_mono_interval (μ := volume) (f := fun t => ‖deriv f t‖) ha hab hb
      (ae_of_all _ fun _ => norm_nonneg _) (cd.intervalIntegrable 0 1)
    exact hlocal.trans hglobal
  have hxy : ‖f x - f y‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv f t‖ := by
    obtain h | h := le_total y x
    · exact hvariation hy.1 hx.2 h
    · rw [norm_sub_rev]
      exact hvariation hx.1 hy.2 h
  have e : f x = f y + (f x - f y) := by abel
  calc
    ‖f x‖ ≤ ‖f y‖ + ‖f x - f y‖ := by nth_rw 1 [e]; exact norm_add_le _ _
    _ ≤ _ := add_le_add havg hxy


private abbrev unitInterval := Icc (0 : ℝ) 1

private theorem unitInterval_norm_partialY (f : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : ℝ) (hy : y ∈ unitInterval) :
    ‖f (x,y)‖ ≤ (∫ t in unitInterval, ‖f (x,t)‖) + (∫ t in unitInterval, ‖partialY f (x,t)‖) := by
  have slice : ContDiff ℝ 1 (fun t => f (x,t)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have he : deriv (fun t => f (x,t)) = fun t => partialY f (x,t) :=
    funext fun t => (hasDerivAt_partialY_slice_of_contDiff_one f hf x t).deriv
  have h := norm_le_integral_norm_add_integral_norm_deriv slice hy
  rw [he, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  exact h

private theorem unitInterval_norm_partialX (f : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : ℝ) (hx : x ∈ unitInterval) :
    ‖f (x,y)‖ ≤ (∫ t in unitInterval, ‖f (t,y)‖) + (∫ t in unitInterval, ‖partialX f (t,y)‖) := by
  have slice : ContDiff ℝ 1 (fun t => f (t,y)) := hf.comp (contDiff_id.prodMk contDiff_const)
  have he : deriv (fun t => f (t,y)) = fun t => partialX f (t,y) :=
    funext fun t => (hasDerivAt_partialX_slice_of_contDiff_one f hf t y).deriv
  have h := norm_le_integral_norm_add_integral_norm_deriv slice hx
  rw [he, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  exact h

private def unitSliceNorm (f : ℝ × ℝ → ℝ) (x : ℝ) := ∫ t in unitInterval, ‖f (x,t)‖

private theorem continuous_unitSliceNorm (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Continuous (unitSliceNorm f) :=
  continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => ‖f (x,y)‖) hf.norm isCompact_Icc

private theorem unitSliceNorm_controls (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) {y : ℝ}
    (hy : y ∈ unitInterval) :
    (∫ x in unitInterval, ‖f (x,y)‖) ≤
      (∫ x in unitInterval, unitSliceNorm f x) + (∫ x in unitInterval, unitSliceNorm (partialY f) x) := by
  have im : IntegrableOn (unitSliceNorm f) unitInterval :=
    (continuous_unitSliceNorm f hf.continuous).integrableOn_Icc
  have ip : IntegrableOn (unitSliceNorm (partialY f)) unitInterval :=
    (continuous_unitSliceNorm _ (continuous_partialY_of_contDiff_one f hf)).integrableOn_Icc
  rw [← integral_add im ip]
  have iv : IntegrableOn (fun x => ‖f (x,y)‖) unitInterval :=
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).norm.integrableOn_Icc
  exact setIntegral_mono_on iv (im.add ip) measurableSet_Icc
    (fun x _ => unitInterval_norm_partialY f hf x y hy)

/-- A smooth field on the unit cell is bounded by the four iterated
integrals of the field and the two first and one mixed derivatives. -/
private theorem norm_le_integrals_unitCell (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    ‖f (x,y)‖ ≤
      ((∫ a in unitInterval, unitSliceNorm f a) + (∫ a in unitInterval, unitSliceNorm (partialY f) a)) +
      ((∫ a in unitInterval, unitSliceNorm (partialX f) a) +
        (∫ a in unitInterval, unitSliceNorm (partialY (partialX f)) a)) :=
  (unitInterval_norm_partialX f (hf.of_le (by simp)) x y hx).trans
    (add_le_add (unitSliceNorm_controls f (hf.of_le (by simp)) hy)
      (unitSliceNorm_controls _ ((smooth_partialX f hf).of_le (by simp)) hy))

/-- The closed unit cell used for the periodic Sobolev representatives. -/
abbrev PeriodicUnitCell := ↥(unitInterval ×ˢ unitInterval)

instance : CompactSpace PeriodicUnitCell :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
private abbrev unitMeasure := (cellMeasure 1).prod (cellMeasure 1)

local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private theorem unitSliceNorm_integral_le (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ x in unitInterval, unitSliceNorm f x) ≤
      ‖(continuous_memLp_periodicRectangle 1 1 hf).toLp f‖ := by
  let h := continuous_memLp_periodicRectangle 1 1 hf
  have int : Integrable f unitMeasure := h.integrable (by norm_num)
  have he : (∫ x in unitInterval, unitSliceNorm f x) = ∫ z, ‖f z‖ ∂unitMeasure := by
    rw [integral_prod (fun z => ‖f z‖) int.norm]
    simp only [unitSliceNorm, cellMeasure, inv_one, ENNReal.ofReal_one, one_smul]
  rw [he, integral_norm_eq_lintegral_enorm h.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable, Lp.norm_toLp]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

set_option maxHeartbeats 1500000 in
/-- Pointwise evaluation on the unit cell costs at most four times the
second-order Sobolev graph norm. -/
theorem norm_smoothPeriodic_eval_le_four_h2 (f : smoothPeriodicFunctions 1 1)
    (z : PeriodicUnitCell) :
    ‖f.val z.val‖ ≤ 4 * ‖smoothPeriodicHigherSobolevLinearMap 1 1 2 f‖ := by
  let u := smoothPeriodicHigherSobolevLinearMap 1 1 2 f
  have coord (α : PeriodicDerivativeIndex 2) :
      (∫ x in unitInterval,
        unitSliceNorm (mixedPartial (α.val.1.val,α.val.2.val) f.val) x) ≤ ‖u‖ := by
    let m := mixedPartial (α.val.1.val, α.val.2.val) f.val
    have cm : Continuous m :=
      (repeatedPartialX_smooth α.val.1.val _ (repeatedPartialY_smooth α.val.2.val f.val f.prop.1)).continuous
    have h := unitSliceNorm_integral_le _ cm
    have e : (continuous_memLp_periodicRectangle 1 1 cm).toLp m = u.val α := by
      apply Lp.ext
      exact (MemLp.coeFn_toLp _).trans (smoothPeriodicHigherSobolevJet_coe 1 1 2 f α).symm
    rw [e] at h
    exact h.trans (norm_le_pi_norm u.val α)
  have h0 := coord ⟨(0,0), by decide⟩
  have hx := coord ⟨(1,0), by decide⟩
  have hy := coord ⟨(0,1), by decide⟩
  have hm := coord ⟨(1,1), by decide⟩
  change (∫ x in unitInterval, unitSliceNorm f.val x) ≤ ‖u‖ at h0
  change (∫ x in unitInterval, unitSliceNorm (partialX f.val) x) ≤ ‖u‖ at hx
  change (∫ x in unitInterval, unitSliceNorm (partialY f.val) x) ≤ ‖u‖ at hy
  change (∫ x in unitInterval, unitSliceNorm (partialX (partialY f.val)) x) ≤ ‖u‖ at hm
  rw [smooth_partialX_partialY_commute _ f.prop.1] at hm
  exact (norm_le_integrals_unitCell _ f.prop.1 z.prop.1 z.prop.2).trans (by linarith only [h0,hx,hy,hm])

private def unitSmoothRestriction : smoothPeriodicFunctions 1 1 →ₗ[ℝ] C(PeriodicUnitCell, ℝ) :=
  { toFun := fun f => ⟨fun z => f.val z.val, f.prop.1.continuous.comp continuous_subtype_val⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem norm_unitSmoothRestriction_le (f : smoothPeriodicFunctions 1 1) :
    ‖unitSmoothRestriction f‖ ≤ 4 * ‖smoothPeriodicHigherSobolevLinearMap 1 1 2 f‖ := by
  exact (ContinuousMap.norm_le _ (by positivity)).mpr fun z => norm_smoothPeriodic_eval_le_four_h2 f z

/-- The order-two graph has a bounded representative continuous on the
closed unit cell. -/
def periodicUnitSobolevH2ToContinuous :
    periodicSobolevHn 1 1 2 →L[ℝ] C(PeriodicUnitCell, ℝ) :=
  unitSmoothRestriction.extendOfNorm (smoothPeriodicHigherSobolevLinearMap 1 1 2)

/-- The extension is the original pointwise field on the smooth core. -/
theorem periodicUnitSobolevH2ToContinuous_on_smooth (f : smoothPeriodicFunctions 1 1)
    (z : PeriodicUnitCell) :
    periodicUnitSobolevH2ToContinuous (smoothPeriodicHigherSobolevLinearMap 1 1 2 f) z = f.val z.val :=
  DFunLike.congr_fun (LinearMap.extendOfNorm_eq
    (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 2) ⟨4,norm_unitSmoothRestriction_le⟩ f) z

theorem norm_periodicUnitSobolevH2ToContinuous_le : ‖periodicUnitSobolevH2ToContinuous‖ ≤ 4 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 2)
    (by norm_num) norm_unitSmoothRestriction_le

private def clampPeriodicUnitCell : C(ℝ × ℝ, PeriodicUnitCell) := by
  let c := Analysis.clampTimeInterval (T := 1) zero_le_one
  refine ⟨fun z => ⟨((c z.1).val,(c z.2).val),(c z.1).prop,(c z.2).prop⟩, ?_⟩
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp c.continuous).comp continuous_fst).prodMk
    ((continuous_subtype_val.comp c.continuous).comp continuous_snd)

private theorem clampPeriodicUnitCell_of_mem {z : ℝ × ℝ} (hz : z ∈ unitInterval ×ˢ unitInterval) :
    clampPeriodicUnitCell z = ⟨z,hz⟩ := by
  apply Subtype.ext
  exact Prod.ext (congrArg Subtype.val (Analysis.clampTimeInterval_apply_of_mem zero_le_one hz.1))
    (congrArg Subtype.val (Analysis.clampTimeInterval_apply_of_mem zero_le_one hz.2))

private def unitContinuousToL2 : C(PeriodicUnitCell, ℝ) →L[ℝ] PeriodicRectangleL2 1 1 :=
  (BoundedContinuousFunction.toLp 2 unitMeasure ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM ℝ ℝ clampPeriodicUnitCell).comp
      (ContinuousMap.linearIsometryBoundedOfCompact PeriodicUnitCell ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem unitContinuousToL2_ae (g : C(PeriodicUnitCell, ℝ)) :
    unitContinuousToL2 g =ᵐ[unitMeasure] fun z => g (clampPeriodicUnitCell z) :=
  BoundedContinuousFunction.coeFn_toLp 2 unitMeasure ℝ _

set_option maxHeartbeats 1700000 in
/-- The extension to continuous functions represents the value
coordinate of the Sobolev graph almost everywhere on the unit cell. -/
theorem periodicUnitSobolevH2ToContinuous_ae (u : periodicSobolevHn 1 1 2) :
    ∀ᵐ z ∂unitMeasure, ∀ hz : z ∈ unitInterval ×ˢ unitInterval,
      periodicUnitSobolevH2ToContinuous u ⟨z,hz⟩ =
        u.val (⟨(0,0), by decide⟩ : PeriodicDerivativeIndex 2) z := by
  let R := unitContinuousToL2.comp periodicUnitSobolevH2ToContinuous
  let α : PeriodicDerivativeIndex 2 := ⟨(0,0),by decide⟩
  let P := (ContinuousLinearMap.proj α).comp (periodicSobolevHn 1 1 2).subtypeL
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 2
  have hn : unitMeasure = rectangleMeasure 1 1 := by simp [unitMeasure, cellMeasure, rectangleMeasure]
  have support : ∀ᵐ z ∂unitMeasure, z ∈ unitInterval ×ˢ unitInterval := by
    rw [hn]
    exact rectangleMeasure_ae_mem 1 1
  have eq (v : periodicSobolevHn 1 1 2) : R v = P v := by
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 2).induction_on v
      (isClosed_eq R.continuous P.continuous) fun f => ?_
    apply Lp.ext
    have H := unitContinuousToL2_ae (periodicUnitSobolevH2ToContinuous (j f))
    have J := smoothPeriodicHigherSobolevJet_coe 1 1 2 f α
    filter_upwards [H,J,support] with z hR hp hz
    change unitContinuousToL2 (periodicUnitSobolevH2ToContinuous (j f)) z =
      smoothPeriodicHigherSobolevJet 1 1 2 f α z
    rw [hR, clampPeriodicUnitCell_of_mem hz, periodicUnitSobolevH2ToContinuous_on_smooth, hp]
    rfl
  have H := unitContinuousToL2_ae (periodicUnitSobolevH2ToContinuous u)
  have he : unitContinuousToL2 (periodicUnitSobolevH2ToContinuous u) = P u := eq u
  filter_upwards [H] with z hz hz'
  rw [clampPeriodicUnitCell_of_mem hz', he] at hz
  exact hz.symm

end
end DufetelleMath.MathematicalFinance
