/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothClassEvolutionTransport

/-! Transporting a zero-trace equation with its form and flux source together. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => X →L[ℝ] ℝ
local notation "B" => ↥(Lp Y 2 τ)
local notation "S" => ↥(Lp (X →L[ℝ] Y) ⊤ τ)

/-- When both the form and the load intertwine with the shifts, the whole
translated orbit satisfies the transported zero-trace equation. -/
theorem zeroTraceEvolutionOfClass_graphMap_eq_load
    (J : X →L[ℝ] Y) (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (hJ : J.comp P = Q.comp J)
    (A₀ A₁ : S) (F₀ F₁ : B) (g : zeroTraceTimeGraph (μ := τ) J 0)
    (hA : ∀ᵐ t ∂τ, (A₁ t).comp P = Q.comp (A₀ t))
    (hF : F₁ = Q.compLpL 2 τ F₀)
    (hg : zeroTraceEvolutionOfClass J A₀ g = F₀) :
    zeroTraceEvolutionOfClass J A₁ (zeroTraceTimeGraphMap J J 0 P Q hJ g) = F₁ := by
  calc
    _ = Q.compLpL 2 τ (zeroTraceEvolutionOfClass J A₀ g) :=
      zeroTraceEvolutionOfClass_comp_graphMap J P Q hJ A₀ A₁ hA g
    _ = _ := (congrArg (Q.compLpL 2 τ) hg).trans hF.symm

end DufetelleMath.Analysis
