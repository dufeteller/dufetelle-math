/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph
import DufetelleMath.MathematicalFinance.CIRPriceShiftWeight
import Foundations.Analysis.MixedTestCorrection

/-! Exchange the price and factor divergences for the localized gamma current. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.Probability

local notation "E" => (ℝ × ℝ)
local notation "dx" => ((1,0) : E)
local notation "dy" => ((0,1) : E)

private noncomputable def mixedCurrent (ν rate j : ℝ) (c : ℝ → ℝ) (u : cirInteriorTests) (z : E) :=
  cirPriceBandWeight j z.1 * c z.1 * (z.2 * gammaPDFReal ν rate z.2) * u.val z

private theorem mixedCurrent_smooth (ν rate j : ℝ) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (u : cirInteriorTests) : ContDiff ℝ 1 (mixedCurrent ν rate j c u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport u.val
  · have hy : 0 < z.2 := u.prop.2.2 hz
    have hg : ContDiffAt ℝ 1 (gammaPDFReal ν rate) z.2 := by
      have hp : ContDiffAt ℝ 1 (fun y : ℝ => y^(ν-1)) z.2 :=
        contDiffAt_id.rpow_const_of_ne hy.ne'
      have he : ContDiff ℝ 1 (fun y : ℝ => Real.exp (-(rate*y))) := by fun_prop
      refine ((contDiffAt_const (c := rate^ν/Real.Gamma ν) |>.mul hp).mul he.contDiffAt
        ).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with y h
      rw [gammaPDFReal, ite_eq_left (le_of_lt h)]
    have hw := (contDiff_cirPriceBandWeight j).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    exact ((((hw.mul hc).comp contDiff_fst).contDiffAt).mul
      (contDiffAt_snd.mul (hg.comp z contDiffAt_snd))).mul
        (u.prop.1.of_le (by simp)).contDiffAt
  · have he : mixedCurrent ν rate j c u =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp only [mixedCurrent,hy,Pi.zero_apply,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem mixedCurrent_dy (ν rate j : ℝ) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (u : cirInteriorTests) (z : E) (hz : 0 < z.2) :
    fderiv ℝ (mixedCurrent ν rate j c u) z dy =
      cirEnergyDensity ν rate j false z * (c z.1 *
        (z.2 * fderiv ℝ u.val z dy + (ν - rate*z.2) * u.val z)) := by
  have ht := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hu : HasDerivAt (fun y => u.val (z.1,y)) (fderiv ℝ u.val z dy) z.2 :=
    (u.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 ht
  have hf : HasDerivAt (fun y => mixedCurrent ν rate j c u (z.1,y))
      (fderiv ℝ (mixedCurrent ν rate j c u) z dy) z.2 := by
    have hd := ((mixedCurrent_smooth ν rate j (c := c) hc u).differentiable (by norm_num) z).hasFDerivAt
    exact hd.comp_hasDerivAt z.2 ht
  have h := ((hasDerivAt_mul_gammaPDFReal_interior ν rate z.2 hz).const_mul
    (cirPriceBandWeight j z.1 * c z.1)).fun_mul hu
  rw [hf.unique h]
  simp only [cirEnergyDensity,Bool.false_eq_true,ite_false,mul_one]
  ring

private theorem mixedCurrent_dx (ν rate j : ℝ) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (q : ℝ → ℝ) (u : cirInteriorTests) (z : E) :
    fderiv ℝ (mixedCurrent ν rate j c u) z dx -
      (cirPriceBandScore j z.1 - q z.1)*mixedCurrent ν rate j c u z =
      cirEnergyDensity ν rate j false z * (z.2 * (c z.1 * fderiv ℝ u.val z dx +
        (deriv c z.1 + c z.1*q z.1) * u.val z)) := by
  have ht := (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hu : HasDerivAt (fun x => u.val (x,z.2)) (fderiv ℝ u.val z dx) z.1 :=
    (u.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 ht
  have hf : HasDerivAt (fun x => mixedCurrent ν rate j c u (x,z.2))
      (fderiv ℝ (mixedCurrent ν rate j c u) z dx) z.1 := by
    have hd := ((mixedCurrent_smooth ν rate j (c := c) hc u).differentiable (by norm_num) z).hasFDerivAt
    exact hd.comp_hasDerivAt z.1 ht
  have hw : HasDerivAt (cirPriceBandWeight j)
      (cirPriceBandWeight j z.1 * cirPriceBandScore j z.1) z.1 := by
    have h := (cirPriceBandWeight_logDeriv j z.1).1.exp
    have he : (fun y => Real.exp (Real.log (cirPriceBandWeight j y))) = cirPriceBandWeight j :=
      funext fun _ => Real.exp_log (Real.exp_pos _)
    rwa [he, Real.exp_log (show 0 < cirPriceBandWeight j z.1 from Real.exp_pos _)] at h
  have h := ((hw.fun_mul (hc.differentiable (by norm_num) z.1).hasDerivAt).mul_const
    (z.2 * gammaPDFReal ν rate z.2)).fun_mul hu
  rw [hf.unique h]
  simp only [mixedCurrent,cirEnergyDensity,Bool.false_eq_true,ite_false,mul_one]
  ring

private theorem light_density_pairing {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (P : E → ℝ) :
    (∫ z, P z ∂cirEnergyMeasure ν rate j false) = ∫ z, cirEnergyDensity ν rate j false z * P z := by
  rw [cirEnergyMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (cirEnergyDensity_measurable ν rate j false).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (cirEnergyDensity_nonneg hν hr j false z),smul_eq_mul]

/-- At the light weight the horizontal covariance flux paired with the
corrected price test is the vertical divergence pairing. The score q is the
logarithmic derivative of the reference price density. -/
theorem cirMixedCurrent_on_tests {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) {c q : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hq : Continuous q) (u v : cirInteriorTests) :
    (∫ z, c z.1 * (z.2 * fderiv ℝ u.val z dy + (ν - rate*z.2)*u.val z) *
      (fderiv ℝ v.val z dx + (cirPriceBandScore j z.1 - q z.1)*v.val z)
        ∂cirEnergyMeasure ν rate j false) =
    ∫ z, z.2 * (c z.1 * fderiv ℝ u.val z dx + (deriv c z.1 + c z.1*q z.1) * u.val z) *
      fderiv ℝ v.val z dy ∂cirEnergyMeasure ν rate j false := by
  have hw : Continuous (cirPriceBandScore j) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cirPriceBandScore j x).continuousAt
  have hl : Continuous (fun x => cirPriceBandScore j x - q x) := hw.sub hq
  have swap := integral_mixed_flux_partial_swap_corrected (mixedCurrent_smooth ν rate j hc u)
    (v.prop.1.of_le (by simp)) v.prop.2.1 hl
  rw [light_density_pairing hν hr,light_density_pairing hν hr]
  refine Eq.trans ?_ (swap.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : 0 < z.2
    · rw [mixedCurrent_dy ν rate j hc u z hz,← mul_assoc]
    · have h : z ∉ tsupport v.val := fun e => hz (v.prop.2.2 e)
      have hd : fderiv ℝ v.val z dx = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ v.val x dx) fun e => h (tsupport_fderiv_apply_subset ℝ dx e)
      rw [hd,image_eq_zero_of_notMem_tsupport h,mul_zero,add_zero,mul_zero,mul_zero,mul_zero]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mixedCurrent_dx ν rate j hc q u z,mul_assoc (cirEnergyDensity ν rate j false z)]

end DufetelleMath.MathematicalFinance
