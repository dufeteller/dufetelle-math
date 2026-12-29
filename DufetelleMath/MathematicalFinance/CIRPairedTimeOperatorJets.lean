/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeGraphOperatorJets
import DufetelleMath.MathematicalFinance.CIRPairedGraphPathEvaluation

/-! Realize a translated system using only the variable parts of the two diagonals and three source actions. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι : Type*} {V W X U Y Z : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  (T : ι → ℝ) (hT : ∀ i, 0 ≤ T i)
  (J : ∀ i, V i →L[ℝ] Y i) (K : ∀ i, W i →L[ℝ] Z i)
  (A : ∀ i, ℝ → Icc (0:ℝ) (T i) → V i →L[ℝ] Y i)
  (B : ∀ i, ℝ → Icc (0:ℝ) (T i) → W i →L[ℝ] Z i)
  (D : ∀ i, ℝ → Icc (0:ℝ) (T i) → X i →L[ℝ] Y i)
  (H : ∀ i, ℝ → Icc (0:ℝ) (T i) → U i →L[ℝ] Z i)
  (F : ∀ i, ℝ → Icc (0:ℝ) (T i) → V i →L[ℝ] Z i)

local notation "τ" => fun i => volume.restrict (Ioc 0 (T i))
local notation "π₀[" i "]" => projIcc 0 (T i) (hT i)
local notation "G₀[" i "]" => (zeroTraceTimeGraph (μ := τ i) (J i) 0 : Type)
local notation "G₁[" i "]" => (zeroTraceTimeGraph (μ := τ i) (K i) 0 : Type)
local notation "Y₀[" i "]" => (Lp (Y i) 2 (τ i) : Type)
local notation "Y₁[" i "]" => (Lp (Z i) 2 (τ i) : Type)
local notation "Paths[" i "]" => PairedGraphPaths (Lp (X i) 2 (τ i)) (Lp (U i) 2 (τ i))
  (G₀[i]) (G₁[i]) (Y₀[i]) (Y₁[i])

def HasPairedTimeOperatorJets (n : ℕ) : Prop :=
  HasTimeOperatorJets τ (n+1) (fun i h t => A i h (π₀[i] t) - A i 0 (π₀[i] t)) ∧
  HasTimeOperatorJets τ n (fun i h t => B i h (π₀[i] t) - B i 0 (π₀[i] t)) ∧
  HasTimeOperatorJets τ (n+1) (fun i h t => D i h (π₀[i] t)) ∧
  HasTimeOperatorJets τ n (fun i h t => H i h (π₀[i] t)) ∧
  HasTimeOperatorJets τ n (fun i h t => F i h (π₀[i] t))

def HasPairedTranslatedPaths (n : ℕ) : Prop :=
  ∃ M : ∀ i, Paths[i], HasPairedGraphJets n M ∧ ∀ i h,
    IsPairedOrbitEquation (hT i) (J i) (K i) (A i h) (B i h) (D i h) (H i h) (F i h) ((M i).atShift h)

theorem exists_pairedTranslatedPaths {n : ℕ}
    (E : ∀ i, G₀[i] →L[ℝ] Y₀[i]) (L : ∀ i, G₁[i] →L[ℝ] Y₁[i])
    (he : ∀ i u, E i u =ᵐ[τ i] fun t => u.val.2 t + A i 0 (π₀[i] t) (u.val.1 t))
    (hl : ∀ i v, L i v =ᵐ[τ i] fun t => v.val.2 t + B i 0 (π₀[i] t) (v.val.1 t))
    (hj : HasPairedTimeOperatorJets T hT A B D H F n) :
    HasPairedTranslatedPaths T hT J K A B D H F n := by
  obtain ⟨a,ha,ea⟩ := exists_uniformTimeGraphEvolution (μ := τ) J
    (fun i h t => A i h (π₀[i] t)) E he hj.1
  obtain ⟨b,hb,eb⟩ := exists_uniformTimeGraphEvolution (μ := τ) K
    (fun i h t => B i h (π₀[i] t)) L hl hj.2.1
  obtain ⟨d,hd,ed⟩ := hj.2.2.1
  obtain ⟨g,hg,eg⟩ := hj.2.2.2.1
  obtain ⟨f,hf,ef⟩ := exists_uniformTimeGraphAction J hj.2.2.2.2
  let M := fun i => (⟨a i,b i,d i,g i,f i⟩ : Paths[i])
  refine ⟨M,⟨ha,hb,hd,hg,hf⟩,fun i h => ⟨ea i h,eb i h,ed i h,?_⟩⟩
  intro u v
  refine (Lp.coeFn_add (g i h u) (f i h v)).trans ?_
  filter_upwards [eg i h u, ef i h v] with t e₁ e₂
  exact congrArg₂ (· + ·) e₁ e₂

end DufetelleMath.MathematicalFinance
