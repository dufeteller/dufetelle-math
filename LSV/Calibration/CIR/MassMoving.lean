/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassCutoffs

/-!
# Balance equation for a single moving product with its finest mass
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)

open Truncated (Expr)
open Chain (Pulse area tested)
variable {ι : Type} (s : ι → ℕ) (pick : ℕ → ι) (v : ℕ → ℝ) (a : ℕ)

variable {c d L : ℝ} {ψ η χ : Field}


theorem variation_expr (hs : ∀ l ≤ n+i+1, s (pick l) = l) :
    U.expression s ((keptExpr R pick n i).variation (pick (n+i)) (v ∘ s)) =
      U.diffMass R n i v := by
  have he := hs (n+i) (by omega)
  rw [Expr.variation,diffMass]
  exact congrArg₂ Truncated.Test.plus
    (congrArg₂ Truncated.Test.mul (by simp only [Expr.test,Function.comp_apply,he])
      (U.kept_expr R n i s pick hs)) (U.partial_expr R n i s pick v _ he hs)

def movingFlow (z : ℝ × ℝ) :=
  if i = 0 then 0 else (U.diffMass R n i (fun j => U.flow j z)).value z

def movingSource (z : ℝ × ℝ) :=
  if i = 0 then 0 else (U.diffMass R n i (fun j => U.reaction j z)).value z -
    (U.diffMass R n i (fun j => U.flow j z)).dx z

def movingAction (ψ η χ : Field) (z : ℝ × ℝ) :=
  U.F.q.q z * tested ψ η χ (U.moving R n i) (U.movingFlow R n i) (U.movingSource R n i) z

theorem moving_balance (H : Interior D c d) (hw : Integrable U.burden U.law)
    (T : Pulse c d K L ψ η χ) :
    Integrable (U.movingAction R n i ψ η χ) (area c d) ∧
    (∫ z, U.movingAction R n i ψ η χ z ∂area c d) = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · unfold movingAction
    simp [tested,moving,movingFlow,movingSource]
  let r := n+i+1
  let s : Fin (r+1) → ℕ := Fin.val
  let pick : ℕ → Fin (r+1) := fun j => ⟨min j r,by omega⟩
  have hs : ∀ l ≤ n+i+1, s (pick l) = l := fun l hl => min_eq_left hl
  have ho := hs 0 (Nat.zero_le _)
  let u := keptExpr R pick n i
  let j := pick (n+i)
  have he : U.exprMass s u j = U.moving R n i := by
    funext z
    have hh : U.moving R n i z = U.layer (n+i) z*(U.kept R n i).value z := by
      cases i with
      | zero => omega
      | succ _ => rfl
    rw [hh,exprMass,show s j = n+i from hs _ (by omega),U.kept_expr R n i s pick hs]
  have hf (f : ℕ → Field) (z) :
      U.applied s u j f z = U.diffMass R n i (fun k => f k z) :=
    U.variation_expr R n i s pick (fun k => f k z) hs
  have hg : U.exprFlux s u j = U.movingFlow R n i := by
    funext z
    simp only [exprFlux,movingFlow,hi.ne',ite_false,hf]
  have hr : U.exprSource s u j = U.movingSource R n i := by
    funext z
    simp only [exprSource,movingSource,hi.ne',ite_false,hf]
  have hh := U.expression_balance s u j ho H hw T
  rw [he,hg,hr] at hh
  exact hh
end Quadratic.Construction
end
end LSV.Calibration.CIR
