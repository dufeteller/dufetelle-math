/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyCalibration

/-!
# Absolute continuity and variation of a conditional profile away from zero
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Profile
variable {ν : ℝ} (P : Profile ν)

variable {r d y : ℝ}


def slope (y : ℝ) := ((ν-1)*P.u y+P.work y)/y
def extension := (Ioi (0:ℝ)).indicator P.u
def debit := (Ioi (0:ℝ)).indicator (fun y => (|ν-1|+1)*P.u y+P.flux y+P.cost y)

theorem slope_ae : ∀ᵐ y ∂ray, HasDerivAt P.u (P.slope y) y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,P.derivative] with y hy hd
  have hp : 0 < y := hy
  have he := (hasDerivAt_rpow_const (x := y) (p := ν-1) (Or.inl hp.ne')).mul (hd.pow 2)
  convert he using 1
  · rfl
  unfold slope work u
  simp only [Pi.pow_apply]
  rw [rpow_sub_one hp.ne' (ν-1),rpow_sub_one hp.ne' ν]
  field_simp
  ring

theorem extended_nonneg (y : ℝ) : 0 ≤ P.extension y :=
  indicator_nonneg (fun _ hy => P.u_nonneg hy) y

theorem extended_int : Integrable P.extension :=
  (integrable_indicator_iff measurableSet_Ioi).mpr P.density

theorem debit_nonneg (y : ℝ) : 0 ≤ P.debit y := by
  apply indicator_nonneg
  intro u hu
  rw [P.flux_eq hu]
  have : 0 < u := hu
  have := P.u_nonneg hu
  have := P.cost_nonneg hu
  positivity

theorem debit_data : Measurable P.debit ∧ Integrable P.debit ∧
    (∫ y, P.debit y) = (|ν-1|+1)+P.M+P.I := by
  have hi : Integrable (fun y => (|ν-1|+1)*P.u y+P.flux y) ray :=
    (P.density.const_mul _).add P.moment
  have hj : Integrable P.cost ray := P.energy
  have hu : Integrable P.u ray := P.density
  have hv : Integrable P.flux ray := P.moment
  refine ⟨?_,(integrable_indicator_iff measurableSet_Ioi).mpr (hi.add hj),?_⟩
  · unfold debit u cost flux
    have := P.mf
    have := P.md
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  rw [debit,integral_indicator measurableSet_Ioi]
  change (∫ y, (|ν-1|+1)*P.u y+P.flux y+P.cost y ∂ray) = _
  rw [integral_add hi hj,integral_add (hu.const_mul _) hv,integral_const_mul,
    show (∫ y, P.u y ∂ray) = 1 from P.mass,mul_one]
  rfl

theorem variation (hr : 0 < r) (hy : r ≤ y) : |P.slope y| ≤ r⁻¹*P.debit y := by
  have hp := hr.trans_le hy
  have hu := P.u_nonneg hp
  have hv := P.cost_nonneg hp
  have hx : 0 ≤ P.flux y := by rw [P.flux_eq hp]; positivity
  have hw : |P.work y| ≤ P.flux y+P.cost y := by
    nlinarith [sq_abs (P.work y),P.work_sq y,sq_nonneg (P.flux y-P.cost y),mul_nonneg hx hv]
  rw [slope,abs_div,abs_of_pos hp,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hr hy).trans
    (div_le_div_of_nonneg_right ((abs_add_le ..).trans ?_) hr.le)
  rw [abs_mul,abs_of_nonneg hu,debit,indicator_of_mem (mem_Ioi.mpr hp)]
  linarith
variable (hr : 0 < r) (hd : 0 ≤ d)
include hr hd

theorem slide (hy : r ≤ y) :
    |P.u (y+d)-P.u y| ≤ r⁻¹*(∫ z in Ioc y (y+d), P.debit z) := by
  have ha := hr.trans_le hy
  have hb := add_pos_of_pos_of_nonneg ha hd
  have hac := P.ac y ha (y+d) hb
  have hc : AbsolutelyContinuousOnInterval P.u y (y+d) := by
    unfold u
    simpa only [pow_two] using (power_ac ha hb (ν-1)).fun_mul (hac.fun_mul hac)
  rw [← increment ha (le_add_of_nonneg_right hd) hc P.slope_ae,← Real.norm_eq_abs,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (P.debit_data.2.1.const_mul r⁻¹).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [Real.norm_eq_abs]
  exact P.variation hr (hy.trans hz.1.le)

theorem factor_drop (y : ℝ) :
    P.extension y - P.extension (y+d) ≤
      (Iio r).indicator P.extension y +
        r⁻¹*(∫ z in Ioc y (y+d), P.debit z) := by
  by_cases h : y < r
  · rw [indicator_of_mem (show y ∈ Iio r from h)]
    exact (sub_le_self _ (P.extended_nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (inv_pos.mpr hr).le (integral_nonneg (P.debit_nonneg))))
  have hy := hr.trans_le (le_of_not_gt h)
  rw [indicator_of_notMem (show y ∉ Iio r from h),zero_add,extension,
    indicator_of_mem (mem_Ioi.mpr hy),indicator_of_mem (mem_Ioi.mpr (add_pos_of_pos_of_nonneg hy hd))]
  exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (P.slide hr hd (le_of_not_gt h)))

theorem factor_distance :
    (∫ y, |P.extension (y+d) - P.extension y|) ≤
      2*((∫ y, (Iio r).indicator P.extension y) + r⁻¹*(d*((|ν-1|+1)+P.M+P.I))) := by
  let c := r⁻¹
  obtain ⟨hm,hi,he⟩ := P.debit_data
  obtain ⟨hj,hj'⟩ := Window.line_slide hm hi hd
  obtain ⟨hk,hk'⟩ := Window.translate P.extended_int d
  have hl := P.extended_int.indicator (measurableSet_Iio (a := r))
  have hg := (hl.fun_add (hj.const_mul c)).const_mul 2
  refine (integral_mono (hk.sub P.extended_int).abs
    (hg.fun_add (hk.sub P.extended_int)) (fun y => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply]
    have hb := P.factor_drop hr hd y
    have hn : 0 ≤ (Iio r).indicator P.extension y :=
      indicator_nonneg (fun _ _ => P.extended_nonneg _) y
    have ht := mul_nonneg (inv_pos.mpr hr).le
      (integral_nonneg (μ := volume.restrict (Ioc y (y+d))) (P.debit_nonneg))
    apply abs_sub_le_iff.mpr
    dsimp only [c] at *
    constructor <;> linarith
  rw [integral_add hg (hk.sub P.extended_int)]
  simp only [Pi.sub_apply]
  rw [integral_sub hk P.extended_int,hk',sub_self,add_zero,integral_const_mul,
    integral_add hl (hj.const_mul c),integral_const_mul,hj',he]

end Profile
end
end LSV.Calibration.CIR
