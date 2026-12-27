/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarMollifier
import LSV.Calibration.CIR.ChainLimit

/-!
# Forward and adjoint spatial convolutions on the line
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open scoped ContDiff
open V5 (bump_compact bump_support)
variable {k : ℝ → ℝ}


def sample (k f : ℝ → ℝ) (x : ℝ) := ∫ y, k (y-x)*f y
def spread (k f : ℝ → ℝ) (x : ℝ) := ∫ y, k (x-y)*f y

theorem product (hk : Continuous k) (hc : HasCompactSupport k) (hf : Integrable f)
    (x : ℝ) :
    Integrable (fun y => k (y-x)*f y) ∧ Integrable (fun y => k (x-y)*f y) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hk
  constructor
  · exact hf.bdd_mul ((hk.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y => hC (y-x))
  exact hf.bdd_mul ((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => hC (x-y))

theorem spread_dx (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hf : Integrable f) (x : ℝ) :
    HasDerivAt (spread k f) (spread (deriv k) f x) x := by
  have hd : ContDiff ℝ ∞ (deriv k) := hk.deriv'
  obtain ⟨C,hC⟩ := hc.deriv.exists_bound_of_continuous hd.continuous
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => k (u-y)*f y) (F' := fun u y => deriv k (u-y)*f y)
    (μ := volume) (bound := fun y => C*‖f y‖) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun u => (product hk.continuous hc hf u).2.aestronglyMeasurable))
    (product hk.continuous hc hf x).2 (product hd.continuous hc.deriv hf x).2.aestronglyMeasurable
    (ae_of_all _ (fun y u _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    (hf.norm.const_mul _) ?_).2
  exact ae_of_all _ (fun y u _ => by
    simpa only [Function.comp_def,mul_one,id_eq] using!
      (((hk.differentiable (by simp) (u-y)).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const y)).mul_const (f y)))

theorem spread_cont (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : Integrable f) :
    Continuous (spread k f) :=
  continuous_iff_continuousAt.mpr fun x => (spread_dx hk hc hf x).continuousAt

theorem sample_meas (hk : Measurable k) (hf : Measurable f) :
    Measurable (sample k f) :=
  ((hk.comp (measurable_snd.sub measurable_fst)).mul
    (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem spread_meas (hk : Measurable k) (hf : Measurable f) :
    Measurable (spread k f) :=
  ((hk.comp (measurable_fst.sub measurable_snd)).mul
    (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem dx_zero (hd : 0 < δ) (hx : δ < |x|) : deriv (scalarScaledBump δ) x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx.not_ge
    (abs_le.mpr (bump_support hd (tsupport_deriv_subset h))))

theorem dx_mass (hd : 0 < δ) : (∫ x, deriv (scalarScaledBump δ) x) = 0 := by
  have hk := scalarScaledBump_smooth δ
  have hi := ((contDiff_infty_iff_deriv.mp hk).2.continuous).intervalIntegrable (μ := volume) (-δ) δ
  have hu : -δ ≤ δ := by linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-δ) δ)
    (fun x hx => dx_zero hd (lt_of_not_ge (mt abs_le.mp hx))),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hk.differentiable (by simp) x).hasDerivAt) hi,
    scalarScaledBump_zero δ hd δ (le_abs_self _),
    scalarScaledBump_zero δ hd (-δ) (by rw [abs_neg]; exact le_abs_self _),sub_self]

theorem dx_bound : ∃ K > (0:ℝ), ∀ δ > (0:ℝ), ∀ x,
    |deriv (scalarScaledBump δ) x| ≤ K/δ^2 := by
  obtain ⟨C,hC⟩ := (entropyScalarKernel_compact 0).deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp (entropyScalarKernel_smooth 0)).2.continuous
  refine ⟨max C 1,one_pos.trans_le (le_max_right _ _),fun δ hd x => ?_⟩
  rw [scalarScaledBump_deriv,abs_div,abs_of_pos (pow_pos hd 2)]
  exact div_le_div_of_nonneg_right ((hC _).trans (le_max_left _ _)) (sq_nonneg _)

end Chain

end
end LSV.Calibration.CIR
