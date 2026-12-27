/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationPotential

/-!
# Limits of the potential, first derivative and localized approximate identity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

variable {g : ℝ → ℝ} {n : ℕ}


def jump (x : ℝ) : ℝ := if x > 0 then 1/2 else if x < 0 then -(1/2) else 0
def green (x : ℝ) := |x|/2

theorem shrink : Tendsto (fun n => (entropyScalarBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem slope_limit (x : ℝ) : Tendsto (fun n => slope n x) atTop (𝓝 (jump x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_trichotomy 0 x with h|h|h
  · filter_upwards [shrink.eventually (gt_mem_nhds h)] with n hn
    simp [jump,h,slope_right n hn.le]
  · simp [← h,slope,primitive,jump]
  filter_upwards [shrink.eventually (gt_mem_nhds (neg_pos.mpr h))] with n hn
  have he := slope_right n hn.le
  rw [slope_odd n] at he
  rw [jump,ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
  linarith

theorem potential_limit (x : ℝ) :
    Tendsto (fun n => potential n x) atTop (𝓝 (green x)) := by
  have hp (y : ℝ) (hy : 0 ≤ y) :
      Tendsto (fun n => potential n y) atTop (𝓝 (green y)) := by
    have hh : (∫ _ : ℝ in Ioc 0 y, (1/2:ℝ)) = green y := by
      rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hy,smul_eq_mul,green,
        abs_of_nonneg hy]
      ring
    simp only [potential,primitive,intervalIntegral.integral_of_le hy,← hh]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (slope_smooth n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (slope_le n)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [jump,ht.1] using slope_limit t
  rcases le_total 0 x with h|h
  · exact hp x h
  simpa only [potential_even _ _,green,abs_neg] using hp (-x) (neg_nonneg.mpr h)

open ContinuousLinearMap
open scoped Convolution

theorem bump_limit (hg : Integrable g (space R)) :
    ∀ᵐ x ∂space R, Tendsto (fun n => ∫ y, g y * entropyScalarKernel n (x-y) ∂space R)
      atTop (𝓝 (g x)) := by
  have hb (n : ℕ) : (entropyScalarBump n).rOut ≤ 2*(entropyScalarBump n).rIn := by
    dsimp [entropyScalarBump]
    field_simp
    exact le_rfl
  have hl := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable shrink
    (Eventually.of_forall hb) (integrable_indicator_iff measurableSet_Icc |>.mpr hg).locallyIntegrable
  filter_upwards [ae_restrict_of_ae hl,ae_restrict_mem measurableSet_Icc] with x hx hx'
  rw [indicator_of_mem hx'] at hx
  refine hx.congr fun n => ?_
  rw [convolution_lsmul_swap,space,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul,indicator_mul_left,entropyScalarKernel]
  exact mul_comm ..

end Compensation

end
end LSV.Calibration.CIR
