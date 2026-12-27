/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Slice

/-!
# Divergence at the boundary threshold for the weighted Gibbs family
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice) {ψ ξ : ℝ}

theorem lower_kernel (hw : S.mode = .weighted) :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ Ioc (0:ℝ) 1, B*y^(-1:ℝ) ≤ S.kernel (S.F 0) y := by
  obtain ⟨α,K,hα,hK,h⟩ := S.lower hw
  obtain ⟨n,hn⟩ := exists_nat_gt ((S.ν+1)/α)
  have he : S.ν + (-α)*(n:ℝ) ≤ -1 := by linarith [(div_lt_iff₀ hα).mp hn]
  have ht := S.thermal
  let C := exp (-(2*K)/S.τ) / (2 * S.τ^n * (n.factorial:ℝ))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun y hy => ?_⟩
  have hp := hy.1
  have hw' : y/2 ≤ S.mode.w y := by
    rw [hw,Mode.w]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by linarith [hy.2])
  have ha := h y hy
  rw [sub_eq_add_neg (1:ℝ) α,Real.rpow_add hp,Real.rpow_one] at ha
  have hb : y^(-α)/S.τ + -(2*K)/S.τ ≤ S.exponent (S.F 0) y := by
    rw [S.exponent_weighted hw _ hp,← add_div]
    apply div_le_div_of_nonneg_right _ ht.le
    have hu : y^(-α)-K ≤ (S.F y-S.F 0)/y :=
      (le_div_iff₀ hp).mpr (by linarith)
    have hv : 0 ≤ y*y^(-α) := by positivity
    linarith [mul_le_of_le_one_right hK hy.2]
  have hj : (y^(-α)/S.τ)^n / (n.factorial:ℝ) * exp (-(2*K)/S.τ) ≤
      exp (S.exponent (S.F 0) y) := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) n)
      (exp_pos _).le) ?_
    rw [← exp_add]
    exact exp_le_exp.mpr hb
  calc
    _ ≤ C*y^(S.ν + (-α)*(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hy.2 he) hc.le
    _ = y/2 * (y^(S.ν-1)*((y^(-α)/S.τ)^n/(n.factorial:ℝ)*exp (-(2*K)/S.τ))) := by
      unfold C
      rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_sub_one hp.ne',div_pow]
      field_simp
    _ ≤ _ := mul_le_mul hw' (mul_le_mul_of_nonneg_left hj (by positivity))
      (by positivity) (S.mode.bounds hp).1.le

theorem divergence (hw : S.mode = .weighted) : ¬ Integrable (S.kernel (S.F 0)) ray := by
  intro hi
  obtain ⟨B,hB,h⟩ := S.lower_kernel hw
  have hh : IntegrableOn (fun y : ℝ => y^(-1:ℝ)) (Ioo 0 1) := by
    refine ((IntegrableOn.mono_set hi (show Ioo 0 1 ⊆ Ioi (0:ℝ) from fun _ hy => hy.1)).div_const B).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _),le_div_iff₀ hB,mul_comm]
    exact h y (Ioo_subset_Ioc_self hy)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hh
  exact lt_irrefl _ hh

theorem continuous_kernel (y : ℝ) : Continuous (fun ψ => S.kernel ψ y) := by
  unfold kernel raw exponent
  fun_prop

theorem weighted_low (hw : S.mode = .weighted) :
    ∃ ψ ∈ S.domain, 1 < S.mass ψ := by
  by_contra! h
  apply S.divergence hw
  refine ⟨(S.kernel_measurable _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono
      (fun _ hy => (S.kernel_pos _ hy).le))).mpr ?_⟩
  let l := 𝓝[>] S.F 0
  have ht : Tendsto (fun ψ : ℝ => ψ) l (𝓝 (S.F 0)) := nhdsWithin_le_nhds
  apply lt_of_le_of_lt _ (show (1:ℝ≥0∞) < ⊤ from ENNReal.one_lt_top)
  calc
    _ = ∫⁻ y, liminf (fun ψ => ENNReal.ofReal (S.kernel ψ y)) l ∂ray := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun y =>
        (ENNReal.tendsto_ofReal ((S.continuous_kernel y).continuousAt.tendsto.comp ht)).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le (μ := ray) (u := l) (fun ψ => (S.kernel_measurable ψ).ennreal_ofReal)
    _ ≤ 1 := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [eventually_mem_nhdsWithin] with ψ hψ
      have ha : ψ ∈ S.domain := fun _ => hψ
      rw [← ofReal_integral_eq_lintegral_ofReal (S.kernel_integrable ha)
        ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => (S.kernel_pos _ hy).le))]
      exact (ENNReal.ofReal_le_ofReal (h ψ ha)).trans_eq ENNReal.ofReal_one

end Slice

end
end LSV.Calibration.CIR
