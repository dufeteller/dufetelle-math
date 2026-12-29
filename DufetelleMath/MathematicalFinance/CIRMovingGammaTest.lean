/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltUniformTime
import DufetelleMath.MathematicalFinance.CIRRelativeScalarMomentProfiles

/-! Inverse tilt of an arbitrary square integrable gamma test. The square norm never increases. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)

noncomputable def cirMovingGammaTest (z : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (-z*y/2)*ψ y

theorem memLp_cirMovingGammaTest (hψ : MemLp ψ 2 γ) {z : ℝ} (hz : 0 ≤ z) :
    MemLp (cirMovingGammaTest z ψ) 2 γ := by
  refine hψ.mono ((by fun_prop : Continuous (fun y : ℝ => Real.exp (-z*y/2))).aestronglyMeasurable.mul
    hψ.aestronglyMeasurable) ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  rw [cirMovingGammaTest,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hy) (by norm_num)))

noncomputable def cirMovingGammaClass (hψ : MemLp ψ 2 γ) {z : ℝ} (hz : 0 ≤ z) : H :=
  (memLp_cirMovingGammaTest hψ hz).toLp _

theorem cirMovingGammaClass_ae (hψ : MemLp ψ 2 γ) {z : ℝ} (hz : 0 ≤ z) :
    cirMovingGammaClass hψ hz =ᵐ[γ] cirMovingGammaTest z ψ :=
  (memLp_cirMovingGammaTest hψ hz).coeFn_toLp

theorem norm_cirMovingGammaClass_le (hψ : MemLp ψ 2 γ) {z : ℝ} (hz : 0 ≤ z) :
    ‖cirMovingGammaClass hψ hz‖ ≤ ‖hψ.toLp ψ‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cirMovingGammaClass_ae hψ hz,hψ.coeFn_toLp,ae_nonneg_gammaMeasure ν rate] with y he h hy
  rw [he,h,cirMovingGammaTest,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hy) (by norm_num)))

theorem norm_cirMovingGammaClass_sub_le (hψ : MemLp ψ 2 γ) (hd : 0 < d)
    {z z' : ℝ} (hz : d ≤ z) (hz' : d ≤ z') :
    ‖cirMovingGammaClass hψ (hd.le.trans hz) - cirMovingGammaClass hψ (hd.le.trans hz')‖ ≤
      |z-z'|/d * ‖hψ.toLp ψ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (cirMovingGammaClass hψ (hd.le.trans hz))
    (cirMovingGammaClass hψ (hd.le.trans hz')),cirMovingGammaClass_ae hψ (hd.le.trans hz),
    cirMovingGammaClass_ae hψ (hd.le.trans hz'),hψ.coeFn_toLp,ae_nonneg_gammaMeasure ν rate] with y he h h' hf hy
  rw [he,Pi.sub_apply,h,h',hf,cirMovingGammaTest,cirMovingGammaTest,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (cirInverseTilt_multiplier_increment_le hd hy hz hz') (norm_nonneg _)

end DufetelleMath.MathematicalFinance
