import DufetelleMath.Analysis

open DufetelleMath.Analysis
open Lean Elab Command
open scoped ContDiff

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The quotient derivative client loaded LSV modules: {models.toList}"

-- A real denominator can divide a vector-valued map in dimension three.
example {f : (Fin 3 → ℝ) → ℝ × ℝ} {g : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h₀ : 1 ≤ ‖g z‖) (h₁ : ‖f z‖ ≤ 1) (h₂ : ‖fderiv ℝ f z‖ ≤ 1)
    (h₃ : ‖fderiv ℝ g z‖ ≤ 1) :
    ‖fderiv ℝ (fun x => (g x)⁻¹ • f x) z‖ ≤ 2 := by
  have h := norm_fderiv_inv_smul_le hf hg (by norm_num : (0 : ℝ) < 1) h₀ h₁ h₂ h₃
  norm_num at h
  exact h

-- The denominator of this quotient vanishes at zero and is negative at the evaluation point.
example : ‖fderiv ℝ (fun x => fderiv ℝ (fun y : ℝ => 1 / y) x 1) (-1)‖ ≤ 8 := by
  have hf : ContDiffAt ℝ 2 (fun _ : ℝ => (1 : ℝ)) (-1) := contDiffAt_const
  have hg : ContDiffAt ℝ 2 (id : ℝ → ℝ) (-1) := contDiff_id.contDiffAt
  have h := norm_fderiv_directional_div_le hf hg 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by simp) (by simp) (by simp) (by simp) (by simp [ContinuousLinearMap.norm_id])
    (by simp) (by simp) (by simp) (by simp)
  norm_num at h ⊢
  exact h
