import DufetelleMath.MathematicalFinance.CIRConstantStateNorm
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalFluxTime
import Foundations.Analysis.TimeContinuousImageGraph

/-! The stationary reference contribution to the perturbed vertical current. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirVerticalFluxAffineGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVerticalFluxAffineSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "M" => cirPerturbedVerticalFluxTime (T := T) hν hr j heavy

/-- Adding the constant reference state gives the affine current estimate,
with the time factor `√T` and an energy mass independent of the price center. -/
theorem exists_cirPerturbedVerticalFluxAffineTime (hT : 0 ≤ T)
    (c : Lp (B × B × B) ⊤ τ) (u : Lp V 2 τ) :
    ∃ (U : V) (F : Lp H 2 τ),
      cirClosedEnergyGraph_component ν rate μ 0 U =ᵐ[μ] (1 : (ℝ × ℝ) → ℝ) ∧
      cirClosedEnergyGraph_component ν rate μ 1 U = 0 ∧ cirClosedEnergyGraph_component ν rate μ 2 U = 0 ∧
      F =ᵐ[τ] (fun t => cirPerturbedVerticalFluxHardy hν hr j heavy (c t).1 (c t).2.1 (c t).2.2 (u t+U)) ∧
      ‖F‖ ≤ cirPerturbedVerticalFluxConstant ν rate*‖c‖*
        (‖u‖+Real.sqrt T*Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ)) := by
  obtain ⟨U,hS,hX,hY,hNorm⟩ := exists_cirClosedEnergyGraph_reference_norm hν hr j heavy
  let g := ContinuousMap.const Θ U
  let v := clampedContinuousTimeToLp hT g
  let w := u+v
  let F := M c w
  have hg : ‖g‖ ≤ ‖U‖ := (ContinuousMap.norm_le _ (norm_nonneg U)).mpr fun _ => le_rfl
  have hv : ‖v‖ ≤ Real.sqrt T*‖U‖ :=
    (norm_clampedContinuousTimeToLp_le hT g).trans (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))
  have hw : w =ᵐ[τ] fun t => u t+U := by
    filter_upwards [Lp.coeFn_add u v,clampedContinuousTimeToLp_ae hT g] with t h₁ h₂
    exact h₁.trans (congrArg (u t+·) h₂)
  have he := cirPerturbedVerticalFluxTime_ae hν hr j heavy c w
  have hF : F =ᵐ[τ] fun t => cirPerturbedVerticalFluxHardy hν hr j heavy (c t).1 (c t).2.1 (c t).2.2 (u t+U) := by
    filter_upwards [he,hw] with t h₁ h₂
    exact h₁.trans (congrArg (cirPerturbedVerticalFluxHardy hν hr j heavy (c t).1 (c t).2.1 (c t).2.2) h₂)
  have hBound : ‖w‖ ≤ ‖u‖+Real.sqrt T*Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ) := by
    rw [← hNorm]
    exact (norm_add_le u v).trans (add_le_add_right hv _)
  have hK : 0 ≤ cirPerturbedVerticalFluxConstant ν rate := by unfold cirPerturbedVerticalFluxConstant; positivity
  exact ⟨U,F,hS,hX,hY,hF,(norm_cirPerturbedVerticalFluxTime_le hν hr j heavy c w).trans
    (mul_le_mul_of_nonneg_left hBound (mul_nonneg hK (norm_nonneg _)))⟩

end DufetelleMath.MathematicalFinance
