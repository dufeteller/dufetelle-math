/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedOrbitSolution

/-! Transporting both equations by bounded graph actions. The
intertwining hypotheses concern only spatial operators at each date. -/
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

theorem pairedOrbitSolution_shift [CompleteSpace Y] [CompleteSpace Z]
    (A' : Icc (0:ℝ) T → V →L[ℝ] Y) (B' : Icc (0:ℝ) T → W →L[ℝ] Z)
    (D' : Icc (0:ℝ) T → X →L[ℝ] Y) (H' : Icc (0:ℝ) T → U →L[ℝ] Z)
    (F' : Icc (0:ℝ) T → V →L[ℝ] Z)
    (P : V →L[ℝ] V) (Q : Y →L[ℝ] Y) (R : W →L[ℝ] W) (S : Z →L[ℝ] Z)
    (I : X →L[ℝ] X) (L : U →L[ℝ] U)
    (hj : J.comp P = Q.comp J) (hk : K.comp R = S.comp K)
    (ha : ∀ t u, A' t (P u) = Q (A t u)) (hb : ∀ t v, B' t (R v) = S (B t v))
    (hd : ∀ t f, Q (D t f) = D' t (I f)) (hh : ∀ t g, S (H t g) = H' t (L g))
    (hr : ∀ t u, F' t (P u) = S (F t u))
    (f : F₀) (g : F₁) (u : G₀) (v : G₁)
    (he : IsPairedOrbitSolution hT J K A B D H F f g u v) :
    IsPairedOrbitSolution hT J K A' B' D' H' F' (I.compLpL 2 τ f) (L.compLpL 2 τ g)
      (zeroTraceTimeGraphMap J J 0 P Q hj u) (zeroTraceTimeGraphMap K K 0 R S hk v) := by
  filter_upwards [he,P.coeFn_compLpL u.val.1,Q.coeFn_compLpL u.val.2,
    R.coeFn_compLpL v.val.1,S.coeFn_compLpL v.val.2,I.coeFn_compLpL f,L.coeFn_compLpL g]
    with t eq h₁ h₂ h₃ h₄ h₅ h₆
  let z := π₀ t
  change Q.compLpL 2 τ u.val.2 t + A' z (P.compLpL 2 τ u.val.1 t) =
    D' z (I.compLpL 2 τ f t) ∧ S.compLpL 2 τ v.val.2 t + B' z (R.compLpL 2 τ v.val.1 t) =
    H' z (L.compLpL 2 τ g t) + F' z (P.compLpL 2 τ u.val.1 t)
  rw [h₁,h₂,h₃,h₄,h₅,h₆,ha,hb,hr,← hd,← hh,← map_add,← map_add,← map_add]
  exact ⟨congrArg Q eq.1,congrArg S eq.2⟩

end DufetelleMath.MathematicalFinance
