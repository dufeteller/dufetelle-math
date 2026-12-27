/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Passing a bounded spatial projection through the weak evolution equation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X X₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (X →L[ℝ] ℝ)
local notation "Y₀" => (X₀ →L[ℝ] ℝ)
local notation "A" => (Lp (X →L[ℝ] Y) ⊤ τ : Type _)
local notation "A₀" => (Lp (X₀ →L[ℝ] Y₀) ⊤ τ : Type _)

/-- The spatial intertwining identity for bounded measurable forms implies
intertwining of the corresponding zero-trace time operators. -/
theorem zeroTraceEvolutionOfClass_intertwines (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀)
    (p : X →L[ℝ] X₀) (r : Y →L[ℝ] Y₀) (hJ : J₀.comp p = r.comp J)
    (a : A) (a₀ : A₀) (ha : ∀ᵐ t ∂τ, r.comp (a t) = (a₀ t).comp p) :
    (r.compLpL 2 τ).comp (zeroTraceEvolutionOfClass J a) =
      (zeroTraceEvolutionOfClass J₀ a₀).comp (zeroTraceTimeGraphMap J J₀ 0 p r hJ) := by
  ext1 g
  let u := g.val.1
  let w := g.val.2
  let f := lpTopOperatorFamily τ 2 a u
  let u₀ := p.compLpL 2 τ u
  let w₀ := r.compLpL 2 τ w
  let f₀ := lpTopOperatorFamily τ 2 a₀ u₀
  change (r.compLpL 2 τ) (w+f) = w₀+f₀
  rw [map_add]
  refine congrArg (w₀+·) ?_
  apply Lp.ext
  filter_upwards [r.coeFn_compLpL f,p.coeFn_compLpL u,
    lpTopOperatorFamily_ae a u,lpTopOperatorFamily_ae a₀ u₀,ha] with t hf hu h h₀ ht
  change (r.compLpL 2 τ f) t = _ at hf
  change u₀ t = _ at hu
  change f t = _ at h
  change f₀ t = _ at h₀
  rw [hf,h,h₀,hu]
  exact DFunLike.congr_fun ht (u t)

end DufetelleMath.Analysis
