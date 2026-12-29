/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedOrbitOrigin
import DufetelleMath.MathematicalFinance.CIRPairedGraphPathEvaluation

/-! Passing from covariance at almost every time to operator identities on the two graphs. -/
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

theorem pairedOrbitTranslation {P : Sys}
    (hp : IsPairedOrbitEquation hT J K A B D H F P)
    (M : PairedGraphPaths F₀ F₁ G₀ G₁ Y₀ Y₁)
    (A' : ℝ → Icc (0:ℝ) T → V →L[ℝ] Y) (B' : ℝ → Icc (0:ℝ) T → W →L[ℝ] Z)
    (D' : ℝ → Icc (0:ℝ) T → X →L[ℝ] Y) (H' : ℝ → Icc (0:ℝ) T → U →L[ℝ] Z)
    (F' : ℝ → Icc (0:ℝ) T → V →L[ℝ] Z)
    (hw : ∀ h, IsPairedOrbitEquation hT J K (A' h) (B' h) (D' h) (H' h) (F' h) (M.atShift h))
    (ha : ∀ t u, A' 0 t u = A t u) (hb : ∀ t v, B' 0 t v = B t v)
    (Q : ℝ → F₀ →L[ℝ] F₀) (R : ℝ → F₁ →L[ℝ] F₁)
    (S : ℝ → G₀ →L[ℝ] G₀) (L : ℝ → G₁ →L[ℝ] G₁)
    (hs : ∀ h f g u v, IsPairedOrbitSolution hT J K A B D H F f g u v →
      IsPairedOrbitSolution hT J K (A' h) (B' h) (D' h) (H' h) (F' h)
        (Q h f) (R h g) (S h u) (L h v)) : M.Realizes Q R S L P := by
  have he := pairedOrbitEquation_diagonals hT J K A B D H F hp (A' 0) (B' 0)
    (D' 0) (H' 0) (F' 0) (hw 0) ha hb
  refine M.realizes_of_shift Q R S L P he.1 he.2 ?_
  intro f g u v hl hh h
  have hx := (pairedOrbitSolution_iff hT J K A B D H F hp f g u v).mpr ⟨hl,hh⟩
  exact (pairedOrbitSolution_iff hT J K (A' h) (B' h) (D' h) (H' h) (F' h)
    (hw h) _ _ _ _).mp (hs h f g u v hx)

end DufetelleMath.MathematicalFinance
