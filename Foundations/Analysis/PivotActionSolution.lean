/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotAction

/-! Initial-value problems for bounded actions on energy states. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)
local notation "G[" S "]" => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)

/-- The primitive identity for a prescribed initial pivot state. -/
def IsPivotActionSolution (S : V →L[ℝ] H) (L : B) (p : H) (u : U) : Prop :=
  (hilbertPivotMass S).compLpL 2 τ u - Lp.const 2 τ (initialPivotDual S p) =
    timePrimitiveLp 0 (-(L u))

/-- Uniqueness reduces to the injectivity of the zero-trace problem. -/
theorem IsPivotActionSolution.unique {S : V →L[ℝ] H} {L : B} {p : H} {u v : U}
    (hu : IsPivotActionSolution S L p u) (hv : IsPivotActionSolution S L p v)
    (hi : Function.Injective (pivotActionEvolution S L)) : u = v := by
  let J := hilbertPivotMass S
  let M := J.compLpL 2 τ
  let P : F →L[ℝ] F := timePrimitiveLp 0
  let C := Lp.const 2 τ (initialPivotDual S p)
  have hmass : M (u-v)-P (-(L (u-v))) = 0 := by
    change M u-C = P (-(L u)) at hu
    change M v-C = P (-(L v)) at hv
    have hp : P (-(L (u-v))) = P (-(L u))-P (-(L v)) := (P.comp (-L)).map_sub u v
    rw [map_sub M,hp,← hu,← hv,sub_sub_sub_cancel_right,sub_self]
  let g : G[S] := ⟨(u-v,-(L (u-v))),hmass⟩
  have hz : pivotActionEvolution S L g = 0 := neg_add_cancel (L (u-v))
  have hz' : g = 0 := hi (hz.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrArg (fun z : G[S] => z.val.1) hz')

/-- A single zero-trace solve corrects any one known solution to a
solution with the same initial value for a different bounded action. -/
theorem IsPivotActionSolution.correct {S : V →L[ℝ] H} {L₀ : B} {p : H} {u : U}
    (hu : IsPivotActionSolution S L₀ p u) (L : B) (g : G[S])
    (hg : pivotActionEvolution S L g = (L-L₀) u) :
    IsPivotActionSolution S L p (u-g.val.1) := by
  let M := (hilbertPivotMass S).compLpL 2 τ
  let D : F →L[ℝ] F := timePrimitiveLp 0
  let C := Lp.const 2 τ (initialPivotDual S p)
  have hm : M g.val.1 - D g.val.2 = 0 := g.prop
  change M u-C = D (-(L₀ u)) at hu
  change M (u-g.val.1)-C = D (-(L (u-g.val.1)))
  rw [map_sub M,sub_right_comm,hu,sub_eq_zero.mp hm,← map_sub D]
  apply congrArg D
  have he : g.val.2 = L u - L₀ u - L g.val.1 := eq_sub_of_add_eq hg
  rw [map_sub L,he]
  abel

end DufetelleMath.Analysis
