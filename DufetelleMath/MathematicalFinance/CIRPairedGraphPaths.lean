/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformRealJetProduct
import Foundations.Analysis.UniformRealJetSolution
import DufetelleMath.MathematicalFinance.CIRPhysicalJetEstimates

/-! Five operator paths attached to translated equations on a pair of graphs. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

structure PairedGraphPaths (F₀ F₁ G₀ G₁ Y₀ Y₁ : Type)
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] where
  light : ℝ → G₀ →L[ℝ] Y₀
  heavy : ℝ → G₁ →L[ℝ] Y₁
  raw : ℝ → F₀ →L[ℝ] Y₀
  flux : ℝ → F₁ →L[ℝ] Y₁
  rank : ℝ → G₀ →L[ℝ] Y₁

section
variable {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

def PairedGraphPaths.Realizes (M : PairedGraphPaths F₀ F₁ G₀ G₁ Y₀ Y₁)
    (Q : ℝ → F₀ →L[ℝ] F₀) (R : ℝ → F₁ →L[ℝ] F₁)
    (S : ℝ → G₀ →L[ℝ] G₀) (T : ℝ → G₁ →L[ℝ] G₁)
    (P : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁) : Prop :=
  M.light 0 = P.light ∧ M.heavy 0 = P.heavy ∧
  ∀ f g u v, P.light u = P.raw f → P.heavy v = P.ranked g u → ∀ t,
    M.light t (S t u) = M.raw t (Q t f) ∧
    M.heavy t (T t v) = M.flux t (R t g) + M.rank t (S t u)
end

variable {ι : Type*} {F₀ F₁ G₀ G₁ Y₀ Y₁ : ι → Type}
  [∀ i, NormedAddCommGroup (F₀ i)] [∀ i, NormedSpace ℝ (F₀ i)]
  [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)]
  [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)]
  [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, NormedSpace ℝ (G₁ i)]
  [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
  [∀ i, NormedAddCommGroup (Y₁ i)] [∀ i, NormedSpace ℝ (Y₁ i)]

local notation "Sys[" i "]" => PairedGraphEquation (F₀ i) (F₁ i) (G₀ i) (G₁ i) (Y₀ i) (Y₁ i)
local notation "Paths[" i "]" => PairedGraphPaths (F₀ i) (F₁ i) (G₀ i) (G₁ i) (Y₀ i) (Y₁ i)

def HasPairedGraphJets (n : ℕ) (M : ∀ i, Paths[i]) : Prop :=
  HasUniformRealJets (n+1) (fun i t => (M i).light t - (M i).light 0) ∧
  HasUniformRealJets n (fun i t => (M i).heavy t - (M i).heavy 0) ∧
  HasUniformRealJets (n+1) (fun i => (M i).raw) ∧
  HasUniformRealJets n (fun i => (M i).flux) ∧
  HasUniformRealJets n (fun i => (M i).rank)

end DufetelleMath.MathematicalFinance
