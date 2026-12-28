/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVariancePerturbationMomentProfiles
import Foundations.Analysis.BoundedBochnerTimePathCLM
import Foundations.Analysis.TimeEnergyOperator

/-! Continuous and bounded Bochner paths of the variance-marked gamma profiles. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => (Lp ℝ 2 γ : Type)
local notation "B" => (Lp ℝ ⊤ γ : Type)

/-- The state and horizontal gamma profiles inherit continuous time paths from the variance mark. -/
noncomputable def cirVarianceMarkedGammaPaths (e : C(Θ,B)) : C(Θ,A) × C(Θ,A) :=
  let P := cirVariancePerturbationMomentProfiles hν hr
  (⟨fun t => (P (e t)).1,continuous_fst.comp (P.continuous.comp e.continuous)⟩,
    ⟨fun t => (P (e t)).2,continuous_snd.comp (P.continuous.comp e.continuous)⟩)

include hT in
/-- The continuous square-integrable profiles give the matched and bounded Bochner data. -/
theorem cirVarianceMarkedGammaPaths_bochner (e : C(Θ,B))
    (hSmooth : ∀ t : Θ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ e t =ᵐ[γ] f) :
    let P := cirVarianceMarkedGammaPaths hν hr e
    let a := P.1
    let b := boundedBochnerTimePath hT a
    let bx := boundedBochnerTimePath hT P.2
    (fun t => a (clampTimeInterval hT t)) =ᵐ[τ] b ∧
      (∀ᵐ t ∂τ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ b t =ᵐ[γ] ψ) ∧
      (∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y) ∧
      ‖a‖ ≤ Real.sqrt (1+1/ν)*‖e‖ ∧ ‖b‖ ≤ Real.sqrt (1+1/ν)*‖e‖ ∧ ‖bx‖ ≤ ‖e‖ := by
  intro P a b bx
  have hP (t : Θ) : ∀ᵐ y ∂γ, a t y = (rate*y/ν)*e t y ∧ P.2 t y*Real.sqrt (rate*y/ν) = a t y :=
    (cirVariancePerturbationMomentProfiles_ae hν hr (e t)).mono (fun _ hy => ⟨hy.1,hy.2.2⟩)
  have ha : ‖a‖ ≤ Real.sqrt (1+1/ν)*‖e‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
    intro t
    exact (norm_cirVariancePerturbationMomentProfiles_le hν hr (e t)).1.trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm e t) (Real.sqrt_nonneg _))
  have hax : ‖P.2‖ ≤ ‖e‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    exact fun t => (norm_cirVariancePerturbationMomentProfiles_le hν hr (e t)).2.trans (ContinuousMap.norm_coe_le_norm e t)
  have htime : ∀ᵐ t ∂τ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  refine ⟨?_,?_,?_,ha,(norm_boundedBochnerTimePath_le hT a).trans ha,
    (norm_boundedBochnerTimePath_le hT P.2).trans hax⟩
  · filter_upwards [htime,boundedBochnerTimePath_ae hT a] with t ht he
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
    exact (congrArg a ((clampTimeInterval_apply_of_mem hT ht').trans (projIcc_of_mem hT ht').symm)).trans he.symm
  · filter_upwards [boundedBochnerTimePath_ae hT a] with t ht
    let s := projIcc 0 T hT t
    obtain ⟨f,hf,he⟩ := hSmooth s
    let m (y : ℝ) := rate*y/ν
    have hm : ContDiff ℝ ∞ m := by dsimp [m]; fun_prop
    refine ⟨fun y => m y*f y,hm.mul hf,?_⟩
    filter_upwards [hP s,he] with y h₁ h₂
    exact (congrArg (fun p : A => p y) ht).trans (h₁.1.trans (congrArg (m y * ·) h₂))
  · filter_upwards [boundedBochnerTimePath_ae hT a,boundedBochnerTimePath_ae hT P.2] with t ht hx
    filter_upwards [hP (projIcc 0 T hT t)] with y hy
    exact (congrArg (fun p : A => p y*Real.sqrt (rate*y/ν)) hx).trans
      (hy.2.trans (congrArg (fun p : A => p y) ht).symm)

end DufetelleMath.MathematicalFinance
