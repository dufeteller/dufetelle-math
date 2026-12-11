import DufetelleMath.Analysis
import DufetelleMath.MeasureTheory

open DufetelleMath.Analysis DufetelleMath.MeasureTheory
open Lean Elab Command MeasureTheory Module
open scoped ContDiff

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The finite-basis client loaded LSV modules: {models.toList}"

-- A vector-valued function on a three-dimensional space only needs its three basis derivatives.
example {f : (Fin 3 → ℝ) → ℝ × ℝ} (hf : Differentiable ℝ f)
    (h : ∀ i, ContDiff ℝ 2 (fun x => fderiv ℝ f x (Pi.basisFun ℝ (Fin 3) i))) :
    ContDiff ℝ 3 f :=
  contDiff_succ_of_fderiv_basis (n := (2 : ℕ∞ω)) (Pi.basisFun ℝ (Fin 3)) (by simp) hf h

-- The source can be any Borel measure.
example (μ : Measure (Fin 3 → ℝ)) {K f : (Fin 3 → ℝ) → ℝ}
    (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    (h₀ : ∀ x, ‖K x‖ ≤ 1) (h₁ : ∀ x, ‖fderiv ℝ K x‖ ≤ 1)
    (hdir : ∀ i, ContDiff ℝ 1 (fun x => fderiv ℝ K x (Pi.basisFun ℝ (Fin 3) i)))
    (h₂ : ∀ i, ∃ B, ∀ x,
      ‖fderiv ℝ (fun y => fderiv ℝ K y (Pi.basisFun ℝ (Fin 3) i)) x‖ ≤ B) :
    ContDiff ℝ 2 (weightedKernelConvolution μ K f) :=
  weightedKernelConvolution_contDiff_two (Pi.basisFun ℝ (Fin 3)) hK hf h₀ h₁ hdir h₂

example (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f μ) (x : ℝ) :
    ‖weightedKernelConvolution μ (fun _ => -2) f x‖ ≤ 2 * ∫ y, ‖f y‖ ∂μ :=
  norm_weightedKernelConvolution_le hf (fun _ => by norm_num) x
