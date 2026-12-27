/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TwoCoordinateEvolutionSolve

/-! Inverting a pair of intertwining equations on complementary sections. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y X₀ X₁ Y₀ Y₁ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

/-- The diagonal intertwining equations yield a triangular inverse with
the coupling and change-of-coordinate factors in its bound. -/
theorem exists_splitEvolutionEquiv_of_intertwining (U : X ≃L[ℝ] X₀ × X₁) (F : Y ≃L[ℝ] Y₀ × Y₁)
    (P : X →L[ℝ] X₀) (I : X₁ →L[ℝ] X) (Q : Y →L[ℝ] Y₀) (L : Y₁ →L[ℝ] Y)
    (A : X →L[ℝ] Y) (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁)
    (hP : ∀ x, (U x).1 = P x) (hI : ∀ x, U.symm (0,x) = I x)
    (hQ : ∀ y, (F y).1 = Q y) (hL : ∀ y, (F (L y)).2 = y)
    (hB : Q.comp A = B.toContinuousLinearMap.comp P)
    (hD : A.comp I = L.comp D.toContinuousLinearMap) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ ‖U.symm.toContinuousLinearMap‖*
        max ‖B.symm.toContinuousLinearMap‖
          (‖D.symm.toContinuousLinearMap‖*(1+‖splitEvolutionCoupling U F A‖*‖B.symm.toContinuousLinearMap‖))*
        ‖F.toContinuousLinearMap‖ := by
  apply exists_splitEvolutionEquiv U F A B D
  · intro x
    have hb : Q (A x) = B (P x) := DFunLike.congr_fun hB x
    exact (hQ (A x)).trans (hb.trans (congrArg (fun u : X₀ => B u) (hP x).symm))
  · intro x
    have hd : A (I x) = L (D x) := DFunLike.congr_fun hD x
    calc
      _ = (F (A (I x))).2 := congrArg (fun u : X => (F (A u)).2) (hI x)
      _ = (F (L (D x))).2 := congrArg (fun y : Y => (F y).2) hd
      _ = _ := hL (D x)

end DufetelleMath.Analysis
