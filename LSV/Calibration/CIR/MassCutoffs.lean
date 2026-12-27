/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassBalance

/-!
# Representing the finite products and their differentials as mass expressions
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


theorem test_zero (f : Truncated.Test) : f.sub (Truncated.Test.constant 0) = f := by
  cases f
  simp [Truncated.Test.sub,Truncated.Test.constant]

def cutExpr (R : Orders P.ν b) (pick : ℕ → ι) (n i : ℕ) : Expr ι :=
  .apply Truncated.clip Truncated.clip_smooth (.ratio (pick i) (pick n)
    (log R.height-log (radius i^R.α)))

def keptExpr (R : Orders P.ν b) (pick : ℕ → ι) (n : ℕ) : ℕ → Expr ι
  | 0 => .ratio (pick (n+1)) (pick n) 0
  | i+1 => .times (keptExpr R pick n i) (cutExpr R pick n (n+i+1))

theorem unitRatio_expr (ha : s (pick a) = a) (hi : s (pick i) = i) :
    U.expression s (Expr.unitRatio (pick a) (v ∘ s) (pick i)) = U.weightedDir v a i := by
  simp only [expression,Expr.unitRatio,Expr.test,Function.comp_apply,ha,hi,test_zero]
  rfl

theorem window_expr (hn : s (pick n) = n) (hi : s (pick i) = i) :
    U.expression s (cutExpr R pick n i) = U.windowTest R n i := by
  simp only [expression,cutExpr,Expr.test,Function.comp_apply,hn,hi]
  rfl

theorem window_expr_scaled (ha : s (pick a) = a) (hn : s (pick n) = n) (hi : s (pick i) = i) :
    U.expression s ((cutExpr R pick n i).scaled (pick a) (v ∘ s)) = U.weightedCut R n i v a := by
  have he := U.unitRatio_expr i s pick v a ha hi
  have hf := U.unitRatio_expr n s pick v a ha hn
  unfold expression at he hf
  simp only [expression,cutExpr,Expr.scaled,Expr.test,Function.comp_apply,hn,hi,he,hf]
  rfl

theorem kept_expr (hs : ∀ l ≤ n+i+1, s (pick l) = l) :
    U.expression s (keptExpr R pick n i) = U.kept R n i := by
  induction i with
  | zero =>
    simp only [expression,keptExpr,Expr.test,Function.comp_apply,hs (n+1) (by omega),
      hs n (by omega),test_zero]
    rfl
  | succ i ih =>
    have hw := U.window_expr R n (n+i+1) s pick (hs _ (by omega)) (hs _ (by omega))
    rw [keptExpr,kept]
    exact congrArg₂ Truncated.Test.mul (ih fun l hl => hs l (by omega)) hw

theorem partial_expr (ha : s (pick a) = a) (hs : ∀ l ≤ n+i+1, s (pick l) = l) :
    U.expression s ((keptExpr R pick n i).scaled (pick a) (v ∘ s)) =
      U.weightedPartial R v n a i := by
  induction i with
  | zero =>
    rw [keptExpr,Expr.scaled,weightedPartial]
    exact congrArg₂ Truncated.Test.sub (U.unitRatio_expr _ s pick v a ha (hs _ (by omega)))
      (U.unitRatio_expr _ s pick v a ha (hs _ (by omega)))
  | succ i ih =>
    have hh : ∀ l ≤ n+i+1, s (pick l) = l := fun l hl => hs l (by omega)
    rw [keptExpr,Expr.scaled,weightedPartial]
    exact congrArg₂ Truncated.Test.plus
      (congrArg₂ Truncated.Test.mul (ih hh)
        (U.window_expr R n _ s pick (hh _ (by omega)) (hh _ le_rfl)))
      (congrArg₂ Truncated.Test.mul (U.kept_expr R n i s pick hh)
        (U.window_expr_scaled R n _ s pick v a ha (hh _ (by omega)) (hh _ le_rfl)))
end Quadratic.Construction
end
end LSV.Calibration.CIR
