/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedTimeOperatorJets

/-! Separate the zero-shift equations from the construction of the translated graph paths. -/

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

def HasInitialTimeDiagonal : Prop :=
  ∃ E : ∀ i, G₀[i] →L[ℝ] Y₀[i],
    ∀ i u, E i u =ᵐ[τ i] fun t => u.val.2 t + A i 0 (π₀[i] t) (u.val.1 t)

theorem exists_pairedTranslatedPaths_of_initial {n : ℕ}
    (he : HasInitialTimeDiagonal T hT J A) (hl : HasInitialTimeDiagonal T hT K B)
    (hj : HasPairedTimeOperatorJets T hT A B D H F n) :
    HasPairedTranslatedPaths T hT J K A B D H F n := by
  obtain ⟨E,hE⟩ := he
  obtain ⟨L,hL⟩ := hl
  exact exists_pairedTranslatedPaths T hT J K A B D H F E L hE hL hj

end DufetelleMath.MathematicalFinance
