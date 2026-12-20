import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalFluxAffineTime
import DufetelleMath.MathematicalFinance.CIRUniformBochnerFluxLoad

/-! The vertical coefficient perturbation as an actual square-time dual load. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirVerticalDualLoadGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVerticalDualLoadSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "W" => (Lp B ⊤ τ : Type)

private noncomputable def verticalOnly : H →L[ℝ] H × H :=
  (0 : H →L[ℝ] H).prod (ContinuousLinearMap.id ℝ H)

omit [IsLocallyFiniteMeasure μ] in
private theorem norm_verticalOnly_le : ‖verticalOnly j heavy (ν := ν) (rate := rate)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change max ‖(0 : H)‖ ‖u‖ ≤ 1*‖u‖
  simp only [norm_zero, max_eq_right (norm_nonneg u),one_mul,le_refl]

/-- Insert the additional physical current into the vertical slot of the
dual flux load, with no horizontal component. -/
noncomputable def cirPerturbedVerticalDualLoad (L σ : W) (f : Lp H 2 τ) : Lp (V →L[ℝ] ℝ) 2 τ :=
  cirBochnerTranslatedFluxLoad hν hr j heavy L σ ((verticalOnly j heavy).compLpL 2 τ f) 0

/-- The extra normalized vertical current gives a bounded physical load
in the actual dual and at either stationary weight. -/
theorem norm_cirPerturbedVerticalDualLoad_le (L σ : W) (f : Lp H 2 τ) (M : ℝ≥0)
    (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) :
    ‖cirPerturbedVerticalDualLoad hν hr j heavy L σ f‖ ≤
      (2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M)*‖f‖ := by
  let P := (verticalOnly j heavy (ν := ν) (rate := rate)).compLpL 2 τ
  let C := 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M
  have hC : 0 ≤ C := by dsimp only [C,cirHardyMultiplierBudget]; positivity
  have hP : ‖P f‖ ≤ ‖f‖ := by
    have hOperator : ‖P‖ ≤ ‖verticalOnly j heavy (ν := ν) (rate := rate)‖ :=
      ContinuousLinearMap.norm_compLpL_le (verticalOnly j heavy)
    exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (hOperator.trans (norm_verticalOnly_le j heavy (ν := ν) (rate := rate))) (norm_nonneg _)).trans_eq (one_mul _))
  exact (norm_cirBochnerTranslatedFluxLoad_zero_uniform_le hν hr j heavy L σ (P f) M hL hσ).trans
    (mul_le_mul_of_nonneg_left hP hC)

/-- The perturbation of the affine vertical load has the asserted
square-time budget in terms of the coefficient norm and the energy of the state. -/
theorem exists_cirPerturbedVerticalAffineDualLoad (hT : 0 ≤ T)
    (L σ : W) (M : ℝ≥0) (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M)
    (b : Lp (B × B × B) ⊤ τ) (u : Lp V 2 τ) :
    ∃ (U : V) (f : Lp H 2 τ) (F : Lp (V →L[ℝ] ℝ) 2 τ),
      cirClosedEnergyGraph_component ν rate μ 0 U =ᵐ[μ] (1 : (ℝ × ℝ) → ℝ) ∧
      cirClosedEnergyGraph_component ν rate μ 1 U = 0 ∧ cirClosedEnergyGraph_component ν rate μ 2 U = 0 ∧
      (f =ᵐ[τ] fun t => cirPerturbedVerticalFluxHardy hν hr j heavy
        (b t).1 (b t).2.1 (b t).2.2 (u t+U)) ∧
      F = cirPerturbedVerticalDualLoad hν hr j heavy L σ f ∧
      ‖F‖ ≤ (2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M)*
        (cirPerturbedVerticalFluxConstant ν rate*‖b‖*
          (‖u‖+Real.sqrt T*Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ))) := by
  obtain ⟨U,f,hS,hX,hY,hf,hNorm⟩ := exists_cirPerturbedVerticalFluxAffineTime hν hr j heavy hT b u
  refine ⟨U,f,cirPerturbedVerticalDualLoad hν hr j heavy L σ f,hS,hX,hY,hf,rfl,?_⟩
  have hC : 0 ≤ 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M := by
    unfold cirHardyMultiplierBudget
    positivity
  exact (norm_cirPerturbedVerticalDualLoad_le hν hr j heavy L σ f M hL hσ).trans
    (mul_le_mul_of_nonneg_left hNorm hC)

end DufetelleMath.MathematicalFinance
