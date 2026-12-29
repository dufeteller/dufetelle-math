/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaFibre

/-! Uniform gamma profiles for the pure price and covariance current throughout the admitted tilt range. -/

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

theorem norm_cirMovingRootFibre_sub_le (w : Bool) {z z' : ℝ} (hz : z ≤ rate/4) (hz' : z' ≤ rate/4) :
    ‖cirMovingRootFibre hν hr w hz - cirMovingRootFibre hν hr w hz'‖ ≤
      ‖Real.sqrt (ν/rate)‖ * (|z-z'| * cirRankProfileCost (memLp_cirRankProfileEnvelope ν₀ hr w)) := by
  have hn : ∀ᵐ y ∂γ[w], 0 ≤ y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_nonneg_gammaMeasure ν rate)
  unfold cirMovingRootFibre
  rw [← smul_sub,norm_smul,← MemLp.toLp_sub]
  exact mul_le_mul_of_nonneg_left (norm_cirMovingRankProfile_sub_le hn
    (memLp_cirRankProfileEnvelope ν₀ hr w) hz hz' (memLp_cirMovingRankProfile ν₀ hr w z (by linarith)) (memLp_cirMovingRankProfile ν₀ hr w z' (by linarith))) (norm_nonneg _)

variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)

noncomputable def cirMovingRootFibrePath (w : Bool) : C(Θ,G[w]) where
  toFun t := cirMovingRootFibre hν hr w (hα t)
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    let C := cirRankProfileCost (memLp_cirRankProfileEnvelope ν₀ hr w)
    have hu : Continuous (fun x => ‖Real.sqrt (ν/rate)‖ * (|α x-α t| * C)) := by fun_prop
    have hz : Tendsto (fun x => ‖Real.sqrt (ν/rate)‖ * (|α x-α t| * C)) (nhds t) (nhds 0) := by
      simpa only [sub_self,abs_zero,zero_mul,mul_zero] using hu.tendsto t
    refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) hz
    rw [dist_eq_norm]
    exact norm_cirMovingRootFibre_sub_le hν hr w (hα u) (hα t)

theorem norm_cirMovingRootFibrePath_le (w : Bool) :
    ‖cirMovingRootFibrePath hν hr α hα w‖ ≤ ‖cirMovingRootFibre hν hr w le_rfl‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    norm_cirMovingRootFibre_le hν hr w (hα t)

end DufetelleMath.MathematicalFinance
