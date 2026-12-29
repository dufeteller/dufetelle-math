/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankProfile
import DufetelleMath.MathematicalFinance.CIRSquareRootGammaFibre

/-! Continuous square-root gamma fibres for the conjugated pure source, uniformly dominated at one quarter of the gamma rate. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ[" b "]" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if b then 1+y else 1))
local notation "G[" b "]" => (Lp ℝ 2 (γ[b]) : Type)
local notation "ν₀" => zero_lt_one.trans hν
local notation "F" => cirMovingRankProfile ν rate
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)

noncomputable def cirMovingRootFibre (w : Bool) {z : ℝ} (hz : z ≤ rate/4) : G[w] :=
  Real.sqrt (ν/rate) • (memLp_cirMovingRankProfile ν₀ hr w z (by linarith)).toLp _

theorem cirMovingRootFibre_ae (w : Bool) {z : ℝ} (hz : z ≤ rate/4) :
    cirMovingRootFibre hν hr w hz =ᵐ[γ[w]] fun y => Real.exp (z*y/2) * Real.sqrt y := by
  let h := memLp_cirMovingRankProfile ν₀ hr w z (by linarith)
  filter_upwards [Lp.coeFn_smul (Real.sqrt (ν/rate)) (h.toLp _),h.coeFn_toLp] with y hy he
  unfold cirMovingRootFibre
  rw [hy,Pi.smul_apply,smul_eq_mul,he,cirMovingRankProfile,mul_left_comm,
    ← Real.sqrt_mul (div_nonneg (ν₀).le hr.le),
    show ν/rate*(rate*y/ν) = y by field_simp [hr.ne',(ν₀).ne']]

theorem norm_cirMovingRootFibre_le (w : Bool) {z : ℝ} (hz : z ≤ rate/4) :
    ‖cirMovingRootFibre hν hr w hz‖ ≤ ‖cirMovingRootFibre hν hr w le_rfl‖ := by
  apply Lp.norm_le_norm_of_ae_le
  have hn : ∀ᵐ y ∂γ[w], 0 ≤ y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_nonneg_gammaMeasure ν rate)
  filter_upwards [hn,cirMovingRootFibre_ae hν hr w hz,cirMovingRootFibre_ae hν hr w le_rfl] with y hy he hf
  rw [he,hf,norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz hy) (by norm_num))) (norm_nonneg _)

theorem cirMovingRootFibre_restrict {z : ℝ} (hz : z ≤ rate/4) :
    cirFactorFibreRestrictHeavy ν rate (cirMovingRootFibre hν hr true hz) =
      cirMovingRootFibre hν hr false hz := by
  have hac : γ[false] ≪ γ[true] := by
    apply Measure.absolutelyContinuous_of_le
    apply withDensity_mono
    filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hy)
  exact Lp.ext ((cirFactorFibreRestrictHeavy_ae ν rate _).trans
    ((hac.ae_eq (cirMovingRootFibre_ae hν hr true hz)).trans
      (cirMovingRootFibre_ae hν hr false hz).symm))

end DufetelleMath.MathematicalFinance
