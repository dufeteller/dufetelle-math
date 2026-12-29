/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedOrbitSolution

/-! The two diagonal graph operators are determined by their almost everywhere forms. -/
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {V W X Y U Z : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : ℝ} (hT : 0 ≤ T) (J : V →L[ℝ] Y) (K : W →L[ℝ] Z)
  (A : Icc (0:ℝ) T → V →L[ℝ] Y) (B : Icc (0:ℝ) T → W →L[ℝ] Z)
  (D : Icc (0:ℝ) T → X →L[ℝ] Y) (H : Icc (0:ℝ) T → U →L[ℝ] Z)
  (F : Icc (0:ℝ) T → V →L[ℝ] Z)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "π₀" => projIcc 0 T hT
local notation "G₀" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) K 0 : Type)
local notation "Y₀" => (Lp Y 2 τ : Type)
local notation "Y₁" => (Lp Z 2 τ : Type)
local notation "F₀" => (Lp X 2 τ : Type)
local notation "F₁" => (Lp U 2 τ : Type)
local notation "Sys" => PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁

theorem pairedOrbitEquation_diagonals {P R : Sys}
    (hp : IsPairedOrbitEquation hT J K A B D H F P)
    (A' : Icc (0:ℝ) T → V →L[ℝ] Y) (B' : Icc (0:ℝ) T → W →L[ℝ] Z)
    (D' : Icc (0:ℝ) T → X →L[ℝ] Y) (H' : Icc (0:ℝ) T → U →L[ℝ] Z)
    (F' : Icc (0:ℝ) T → V →L[ℝ] Z)
    (hr : IsPairedOrbitEquation hT J K A' B' D' H' F' R)
    (ha : ∀ t u, A' t u = A t u) (hb : ∀ t v, B' t v = B t v) :
    R.light = P.light ∧ R.heavy = P.heavy := by
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hr.1 u,hp.1 u] with t h₁ h₂
    exact h₁.trans ((congrArg (u.val.2 t + ·) (ha _ _)).trans h₂.symm)
  · apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hr.2.1 v,hp.2.1 v] with t h₁ h₂
    exact h₁.trans ((congrArg (v.val.2 t + ·) (hb _ _)).trans h₂.symm)

end DufetelleMath.MathematicalFinance
