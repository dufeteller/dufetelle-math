/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SemiStaticHedge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Static replication of the logarithmic square by a continuum of vanilla strikes. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The signed strike weight for the squared logarithmic return. -/
noncomputable def logSquaredVanillaWeight (spot strike : ℝ) : ℝ :=
  2 * (1-Real.log (strike / spot)) / strike^2

private theorem hasDerivAt_log_ratio {spot x : ℝ} (hs : 0 < spot) (hx : 0 < x) :
    HasDerivAt (fun z => Real.log (z / spot)) x⁻¹ x := by
  have hD : HasDerivAt (fun z : ℝ => z / spot) (1 / spot) x := (hasDerivAt_id x).div_const spot
  have h := (Real.hasDerivAt_log (div_pos hx hs).ne').scomp x hD
  have he : (1 / spot) • ((x / spot)⁻¹) = x⁻¹ := by
    change (1 / spot) * ((x / spot)⁻¹) = x⁻¹
    field_simp [hs.ne', hx.ne']
  rw [he] at h
  exact h

private theorem hasDerivAt_logSquared {spot x : ℝ} (hs : 0 < spot) (hx : 0 < x) :
    HasDerivAt (fun z => (Real.log (z / spot))^2) (2 * Real.log (x / spot) / x) x := by
  have h := (hasDerivAt_log_ratio hs hx).pow 2
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv]

private theorem hasDerivAt_logSquaredSlope {spot x : ℝ} (hs : 0 < spot) (hx : 0 < x) :
    HasDerivAt (fun z => 2 * Real.log (z / spot) / z) (logSquaredVanillaWeight spot x) x := by
  have h := ((hasDerivAt_log_ratio hs hx).const_mul 2).div (hasDerivAt_id x) hx.ne'
  have he : (2 * x⁻¹ * x-2 * Real.log (x / spot) * 1) / x^2 = logSquaredVanillaWeight spot x := by
    dsimp only [logSquaredVanillaWeight]
    field_simp [hx.ne']
  change HasDerivAt ((fun y => 2 * Real.log (y / spot)) / id) (logSquaredVanillaWeight spot x) x
  simpa only [id_eq, he] using h

private theorem continuousOn_logSquaredVanillaWeight {spot : ℝ} (hs : 0 < spot) :
    ContinuousOn (logSquaredVanillaWeight spot) (Ioi 0) := by
  have hLog : ContinuousOn (fun z => Real.log (z / spot)) (Ioi (0:ℝ)) := fun x hx =>
    (hasDerivAt_log_ratio hs hx).continuousAt.continuousWithinAt
  exact (((continuousOn_const.sub hLog).const_mul 2).div (continuousOn_id.pow 2)
    (fun z hz => pow_ne_zero _ (mem_Ioi.mp hz).ne'))

private theorem integral_logSquaredVanillaWeight_add {spot a b : ℝ} (hs : 0 < spot)
    (ha : 0 < a) (hab : a ≤ b) (target : ℝ) :
    (∫ x in a..b, logSquaredVanillaWeight spot x * (target-x)) =
      (Real.log (b / spot))^2+(target-b) * (2 * Real.log (b / spot) / b)-
        ((Real.log (a / spot))^2+(target-a) * (2 * Real.log (a / spot) / a)) := by
  let H := fun x => (Real.log (x / spot))^2+(target-x) * (2 * Real.log (x / spot) / x)
  have hDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt H (logSquaredVanillaWeight spot x * (target-x)) x := by
    have hLinear : HasDerivAt (fun x => target-x) (-1) x := (hasDerivAt_id x).const_sub target
    have h := (hasDerivAt_logSquared hs hx).add (hLinear.mul (hasDerivAt_logSquaredSlope hs hx))
    convert h using 1
    ring
  have hCont : ContinuousOn H (Icc a b) := fun x hx => (hDeriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hInt : IntervalIntegrable (fun x => logSquaredVanillaWeight spot x * (target-x)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact ((continuousOn_logSquaredVanillaWeight hs).mono (fun x hx => ha.trans_le hx.1)).mul (by fun_prop)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hCont (fun x hx => hDeriv (ha.trans hx.1)) hInt

/-- Static squared-log replication path by path for positive spot and
underlying. Only strikes with nonzero vanilla payoff contribute to the two
integrals below and above the spot. -/
theorem logSquared_eq_vanillaPriceStrip {spot underlying : ℝ} (hs : 0 < spot) (hu : 0 < underlying) :
    (Real.log (underlying / spot))^2 =
      (∫ k in Ioc 0 spot, logSquaredVanillaWeight spot k * putPayoff k underlying) +
        (∫ k in Ioi spot, logSquaredVanillaWeight spot k * max (underlying-k) 0) := by
  rcases le_total spot underlying with hsu | hus
  · have hPut : (∫ k in Ioc 0 spot, logSquaredVanillaWeight spot k * putPayoff k underlying) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun k hk => ?_)
      simp only [putPayoff, max_eq_right (sub_nonpos.mpr (hk.2.trans hsu)), mul_zero]
    have hCall := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := fun k => logSquaredVanillaWeight spot k * max (underlying-k) 0)
      measurableSet_Ioi (show Ioc spot underlying ⊆ Ioi spot from fun _ hk => hk.1) (fun k hk => ?_)
    · rw [hPut, zero_add, hCall,← intervalIntegral.integral_of_le hsu]
      have h := intervalIntegral.integral_congr_ae (a := spot) (b := underlying) (μ := volume)
        (f := fun k => logSquaredVanillaWeight spot k * max (underlying-k) 0)
        (g := fun k => logSquaredVanillaWeight spot k * (underlying-k)) (ae_of_all _ fun k hk => by
          rw [uIoc_of_le hsu] at hk
          rw [max_eq_left (sub_nonneg.mpr hk.2)])
      rw [h, integral_logSquaredVanillaWeight_add hs hs hsu]
      simp only [sub_self, zero_mul, add_zero, div_self hs.ne', Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, sub_zero]
    · have h : underlying ≤ k := le_of_lt (lt_of_not_ge (fun h => hk.2 ⟨hk.1, h⟩))
      rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
  · have hCall : (∫ k in Ioi spot, logSquaredVanillaWeight spot k * max (underlying-k) 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun k hk => ?_)
      rw [max_eq_right (sub_nonpos.mpr (hus.trans hk.le)), mul_zero]
    have hPut := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := fun k => logSquaredVanillaWeight spot k * putPayoff k underlying)
      measurableSet_Ioc (show Ioc underlying spot ⊆ Ioc 0 spot from fun _ hk => ⟨hu.trans hk.1, hk.2⟩)
      (fun k hk => ?_)
    · rw [hCall, add_zero, hPut,← intervalIntegral.integral_of_le hus]
      have h := intervalIntegral.integral_congr_ae (a := underlying) (b := spot) (μ := volume)
        (f := fun k => logSquaredVanillaWeight spot k * putPayoff k underlying)
        (g := fun k => -(logSquaredVanillaWeight spot k * (underlying-k))) (ae_of_all _ fun k hk => by
          rw [uIoc_of_le hus] at hk
          rw [putPayoff, max_eq_left (sub_nonneg.mpr hk.1.le)]
          ring)
      rw [h, intervalIntegral.integral_neg, integral_logSquaredVanillaWeight_add hs hu hus]
      simp only [sub_self, zero_mul, add_zero, div_self hs.ne', Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_sub, neg_neg]
    · have h : k ≤ underlying := le_of_not_gt (fun h => hk.2 ⟨h, hk.1.2⟩)
      rw [putPayoff, max_eq_right (sub_nonpos.mpr h), mul_zero]

/-- The signed call-strip weight is absolutely integrable above a positive
spot. A pair of elementary integrable power kernels dominates its tail. -/
theorem integrableOn_logSquaredVanillaWeight_callTail {spot : ℝ} (hs : 0 < spot) :
    IntegrableOn (logSquaredVanillaWeight spot) (Ioi spot) := by
  have h₂ : IntegrableOn (fun k : ℝ => k^(-2:ℝ)) (Ioi spot) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  have h₃ : IntegrableOn (fun k : ℝ => k^(-(3 / 2):ℝ)) (Ioi spot) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  have hDom : IntegrableOn (fun k : ℝ => 2 * k^(-2:ℝ)+(4 / Real.sqrt spot) * k^(-(3 / 2):ℝ)) (Ioi spot) :=
    (h₂.const_mul 2).add (h₃.const_mul _)
  have hw : Measurable (logSquaredVanillaWeight spot) := by
    change Measurable (fun k : ℝ => 2 * (1-Real.log (k / spot)) / k^2)
    fun_prop
  refine hDom.mono' hw.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  change spot < k at hk
  have hk₀ := hs.trans hk
  have hratio : 0 < k / spot := div_pos hk₀ hs
  have hlog₀ : 0 ≤ Real.log (k / spot) := Real.log_nonneg ((one_le_div hs).mpr hk.le)
  have hlog : Real.log (k / spot) ≤ 2 * Real.sqrt (k / spot) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hratio)
    rw [Real.log_sqrt hratio.le] at h
    linarith only [h]
  rw [Real.norm_eq_abs, logSquaredVanillaWeight, abs_div, abs_of_nonneg (sq_nonneg k),
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hnum : |1-Real.log (k / spot)| ≤ 1+2 * Real.sqrt (k / spot) := by
    have h := abs_sub (1:ℝ) (Real.log (k / spot))
    rw [abs_one, abs_of_nonneg hlog₀] at h
    linarith only [h, hlog]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two) (sq_nonneg k) |>.trans_eq ?_
  rw [Real.sqrt_div hk₀.le, Real.rpow_neg hk₀.le, Real.rpow_two]
  have hp : k^(-(3 / 2):ℝ) = Real.sqrt k / k^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_sub hk₀]
    norm_num
  rw [hp]
  ring

/-- The call strip is integrable for every nonnegative underlying value.
Its integral in absolute value is bounded by the value times the absolute
integral of the strike weight. -/
theorem integrableOn_logSquaredCall_and_integral_abs_le {spot underlying : ℝ}
    (hs : 0 < spot) (hu : 0 ≤ underlying) :
    IntegrableOn (fun k => logSquaredVanillaWeight spot k * max (underlying-k) 0) (Ioi spot) ∧
      (∫ k in Ioi spot, |logSquaredVanillaWeight spot k * max (underlying-k) 0|) ≤
        underlying * (∫ k in Ioi spot, |logSquaredVanillaWeight spot k|) := by
  let ν := volume.restrict (Ioi spot)
  let F := fun k => logSquaredVanillaWeight spot k * max (underlying-k) 0
  let A := fun k => underlying * |logSquaredVanillaWeight spot k|
  have hA : Integrable A ν := (integrableOn_logSquaredVanillaWeight_callTail hs).abs.const_mul _
  have hF : Measurable F := by dsimp only [F, logSquaredVanillaWeight]; fun_prop
  have hb : ∀ᵐ k ∂ν, |F k| ≤ A k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk₀ := hs.le.trans (mem_Ioi.mp hk).le
    dsimp only [F, A]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ max (underlying-k) 0 from le_max_right _ _), mul_comm underlying]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith only [hk₀]) hu) (abs_nonneg _)
  have hI : Integrable F ν := hA.mono' hF.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)
  have h := integral_mono_ae hI.abs hA hb
  rw [integral_const_mul] at h
  exact ⟨hI, h⟩

private theorem integrableOn_logSquaredPut_strip {spot underlying : ℝ} (hs : 0 < spot)
    (hu : 0 < underlying) :
    IntegrableOn (fun k => logSquaredVanillaWeight spot k * putPayoff k underlying) (Ioc 0 spot) := by
  let P := fun k => logSquaredVanillaWeight spot k * putPayoff k underlying
  rcases le_total underlying spot with hus | hsu
  · have hInt : IntervalIntegrable P volume underlying spot := by
      apply ContinuousOn.intervalIntegrable_of_Icc hus
      have hP : Continuous (fun k => putPayoff k underlying) := by unfold putPayoff; fun_prop
      exact ((continuousOn_logSquaredVanillaWeight hs).mono (fun x hx => hu.trans_le hx.1)).mul hP.continuousOn
    have hActive : IntegrableOn P (Ioc underlying spot) := hInt.1
    have hInd : IntegrableOn ((Ioc underlying spot).indicator P) (Ioc 0 spot) :=
      (hActive.integrable_indicator measurableSet_Ioc).integrableOn
    refine hInd.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    by_cases h : underlying < k
    · rw [indicator_of_mem (show k ∈ Ioc underlying spot from ⟨h, hk.2⟩)]
    · rw [indicator_of_notMem (show k ∉ Ioc underlying spot from fun hz => h hz.1)]
      simp only [putPayoff, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
  · apply (integrable_const (0:ℝ) : Integrable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Ioc 0 spot))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    simp only [putPayoff, max_eq_right (sub_nonpos.mpr (hk.2.trans hsu)), mul_zero]

private theorem logSquaredPut_nonneg {spot underlying k : ℝ} (hs : 0 < spot) (hk : k ∈ Ioc 0 spot) :
    0 ≤ logSquaredVanillaWeight spot k * putPayoff k underlying := by
  have hlog := Real.log_nonpos (div_nonneg hk.1.le hs.le) ((div_le_iff₀ hs).mpr (by simpa only [one_mul] using hk.2))
  apply mul_nonneg _ (le_max_right _ _)
  unfold logSquaredVanillaWeight
  exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hlog.trans zero_le_one))) (sq_nonneg _)

/-- The expected squared log return is the continuum of put prices below
spot plus call prices above spot, with the signed weight. The first moment
of the underlying controls the call tail. The log square controls the low
strike put region via the pathwise replication. -/
theorem integral_logSquared_eq_vanillaPriceStrip {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → ℝ} {spot : ℝ} (hs : 0 < spot)
    (hS : Integrable S μ) (hS₀ : ∀ᵐ ω ∂μ, 0 < S ω)
    (hLog : Integrable (fun ω => (Real.log (S ω / spot))^2) μ) :
    (∫ ω, (Real.log (S ω / spot))^2 ∂μ) =
      (∫ k in Ioc 0 spot, logSquaredVanillaWeight spot k * (∫ ω, putPayoff k (S ω) ∂μ)) +
        (∫ k in Ioi spot, logSquaredVanillaWeight spot k * (∫ ω, max (S ω-k) 0 ∂μ)) := by
  let l := volume.restrict (Ioc 0 spot)
  let r := volume.restrict (Ioi spot)
  let p := fun w : Ω × ℝ => logSquaredVanillaWeight spot w.2 * putPayoff w.2 (S w.1)
  let c := fun w : Ω × ℝ => logSquaredVanillaWeight spot w.2 * max (S w.1-w.2) 0
  let K := ∫ k, |logSquaredVanillaWeight spot k| ∂r
  have hW : Measurable (logSquaredVanillaWeight spot) := by
    change Measurable (fun k : ℝ => 2 * (1-Real.log (k / spot)) / k^2)
    fun_prop
  have hPM : AEStronglyMeasurable p (μ.prod l) := by
    have hSm := (hS.aestronglyMeasurable.comp_fst (ν := l)).aemeasurable
    exact ((hW.comp measurable_snd).aemeasurable.mul
      ((measurable_snd.aemeasurable.sub hSm).max aemeasurable_const)).aestronglyMeasurable
  have hCM : AEStronglyMeasurable c (μ.prod r) := by
    have hSm := (hS.aestronglyMeasurable.comp_fst (ν := r)).aemeasurable
    exact ((hW.comp measurable_snd).aemeasurable.mul
      ((hSm.sub measurable_snd.aemeasurable).max aemeasurable_const)).aestronglyMeasurable
  have hC : Integrable c (μ.prod r) := by
    have hDom := hS.abs.mul_prod (integrableOn_logSquaredVanillaWeight_callTail hs).abs
    refine hDom.mono' hCM ?_
    have hp : ∀ᵐ w ∂μ.prod r, 0 < S w.1 := Measure.quasiMeasurePreserving_fst.ae hS₀
    have hk : ∀ᵐ w ∂μ.prod r, w.2 ∈ Ioi spot :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi (μ := volume))
    filter_upwards [hp, hk] with w hp hk
    have hk₀ : 0 ≤ w.2 := hs.le.trans (mem_Ioi.mp hk).le
    change ‖logSquaredVanillaWeight spot w.2 * max (S w.1-w.2) 0‖ ≤ |S w.1| *|logSquaredVanillaWeight spot w.2|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ max (S w.1-w.2) 0 from le_max_right _ _), abs_of_pos hp, mul_comm (S w.1)]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith only [hk₀]) hp.le) (abs_nonneg _)
  have hP : Integrable p (μ.prod l) := by
    apply (integrable_prod_iff hPM).mpr
    constructor
    · exact hS₀.mono fun ω hω => integrableOn_logSquaredPut_strip hs hω
    · let A := fun ω => (Real.log (S ω / spot))^2+K * S ω
      have hA : Integrable A μ := hLog.add (hS.const_mul _)
      have hAM : AEStronglyMeasurable (fun ω => ∫ k, ‖p (ω, k)‖ ∂l) μ := hPM.norm.integral_prod_right'
      refine hA.mono' hAM ?_
      filter_upwards [hS₀] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hEq : (∫ k, ‖p (ω, k)‖ ∂l) = ∫ k, p (ω, k) ∂l := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
        rw [Real.norm_eq_abs, abs_of_nonneg (logSquaredPut_nonneg hs hk)]
      rw [hEq]
      have hCall := (integrableOn_logSquaredCall_and_integral_abs_le hs hω.le).2
      have hNeg : -(∫ k, c (ω, k) ∂r) ≤ S ω * K := by
        have hNorm : |∫ k, c (ω, k) ∂r| ≤ ∫ k, |c (ω, k)| ∂r := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := r) (fun k => c (ω, k)))
        exact (neg_le_abs _).trans (hNorm.trans hCall)
      have h := logSquared_eq_vanillaPriceStrip hs hω
      change (Real.log (S ω / spot))^2 = (∫ k, p (ω, k) ∂l)+∫ k, c (ω, k) ∂r at h
      change (∫ k, p (ω, k) ∂l) ≤ (Real.log (S ω / spot))^2+K * S ω
      rw [mul_comm K]
      linarith only [h, hNeg]
  have hPath : (∫ ω, (Real.log (S ω / spot))^2 ∂μ) =
      ∫ ω, (∫ k, p (ω, k) ∂l)+∫ k, c (ω, k) ∂r ∂μ :=
    integral_congr_ae (hS₀.mono fun ω hω => logSquared_eq_vanillaPriceStrip hs hω)
  have hPSwap := integral_integral_swap (μ := μ) (ν := l) (f := fun ω k => p (ω, k)) hP
  have hCSwap := integral_integral_swap (μ := μ) (ν := r) (f := fun ω k => c (ω, k)) hC
  rw [hPath, integral_add hP.integral_prod_left hC.integral_prod_left, hPSwap, hCSwap]
  simp_rw [p, c, integral_const_mul]
  rfl

end DufetelleMath.MathematicalFinance
