import DufetelleMath.MathematicalFinance.CIRVariancePerturbationMomentProfiles
import Foundations.Analysis.BoundedBochnerTimePathCLM
import Foundations.Analysis.TimeEnergyOperator

/-! The continuous and bounded Bochner profiles of a factor-only variance perturbation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
local notation "γ" => gammaMeasure ν rate
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ γ : Type)
local notation "A" => (Lp ℝ 2 γ : Type)
local notation "P" => cirVariancePerturbationMomentProfiles hν hr

/-- A continuous coefficient path gives continuous marked and horizontal profiles. -/
noncomputable def cirVariancePerturbationMomentValueTime (b : C(Θ,B)) : C(Θ,A) :=
  ⟨fun t => (P (b t)).1,((P).continuous.comp b.continuous).fst⟩

noncomputable def cirVariancePerturbationMomentHorizontalTime (b : C(Θ,B)) : C(Θ,A) :=
  ⟨fun t => (P (b t)).2,((P).continuous.comp b.continuous).snd⟩

theorem norm_cirVariancePerturbationMomentTimeProfiles_le (b : C(Θ,B)) :
    ‖cirVariancePerturbationMomentValueTime hν hr b‖ ≤ Real.sqrt (1+1/ν)*‖b‖ ∧
    ‖cirVariancePerturbationMomentHorizontalTime hν hr b‖ ≤ ‖b‖ := by
  refine ⟨(ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg b))).mpr ?_,
    (ContinuousMap.norm_le _ (norm_nonneg b)).mpr ?_⟩
  · intro t
    exact (norm_cirVariancePerturbationMomentProfiles_le hν hr (b t)).1.trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm b t) (Real.sqrt_nonneg _))
  · intro t
    exact (norm_cirVariancePerturbationMomentProfiles_le hν hr (b t)).2.trans (ContinuousMap.norm_coe_le_norm b t)

/-- The bounded time classes satisfy the joint matching and smooth
representation needed to differentiate the variable-profile price moment. -/
theorem cirVariancePerturbationMomentTimeProfiles_ae (d : C(Θ,B))
    (hSmooth : ∀ t : Θ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ d t =ᵐ[γ] f) :
    let a := cirVariancePerturbationMomentValueTime hν hr d
    let x := cirVariancePerturbationMomentHorizontalTime hν hr d
    let b := boundedBochnerTimePath hT a
    let bx := boundedBochnerTimePath hT x
    ((fun t => a (clampTimeInterval hT t)) =ᵐ[τ] b) ∧
    (∀ᵐ t ∂τ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ b t =ᵐ[γ] f) ∧
    (∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y) ∧
    ‖b‖ ≤ Real.sqrt (1+1/ν)*‖d‖ ∧ ‖bx‖ ≤ ‖d‖ := by
  intro a x b bx
  have hTime : ∀ᵐ t ∂τ, projIcc 0 T hT t = clampTimeInterval hT t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hClosed : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    exact (projIcc_of_mem hT hClosed).trans (clampTimeInterval_apply_of_mem hT hClosed).symm
  have ha : b =ᵐ[τ] fun t => a (clampTimeInterval hT t) :=
    (boundedBochnerTimePath_ae hT a).trans (hTime.mono fun _ ht => congrArg a ht)
  have hx : bx =ᵐ[τ] fun t => x (clampTimeInterval hT t) :=
    (boundedBochnerTimePath_ae hT x).trans (hTime.mono fun _ ht => congrArg x ht)
  have hN := norm_cirVariancePerturbationMomentTimeProfiles_le hν hr d
  refine ⟨ha.symm,?_,?_,(norm_boundedBochnerTimePath_le hT a).trans hN.1,
    (norm_boundedBochnerTimePath_le hT x).trans hN.2⟩
  · filter_upwards [ha] with t ht
    let q := clampTimeInterval hT t
    obtain ⟨f,hf,hRep⟩ := hSmooth q
    refine ⟨fun y => (rate*y/ν)*f y, ?_, ?_⟩
    · exact (((contDiff_const.mul contDiff_id).div_const ν).mul hf)
    · have hField := cirVariancePerturbationMomentProfiles_ae hν hr (d q)
      filter_upwards [hField,hRep] with y hp hy
      exact (congrArg (fun z : A => z y) ht).trans (hp.1.trans (congrArg (fun r : ℝ => (rate*y/ν)*r) hy))
  · filter_upwards [ha,hx] with t ht ht'
    have hField := cirVariancePerturbationMomentProfiles_ae hν hr (d (clampTimeInterval hT t))
    filter_upwards [hField] with y hp
    exact (congrArg (fun z : A => z y*Real.sqrt (rate*y/ν)) ht').trans
      (hp.2.2.trans ((congrArg (fun z : A => z y) ht).symm))

end DufetelleMath.MathematicalFinance
