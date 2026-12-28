/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingObservationGraph

/-! Transport to a closed subspace equipped with its own pivot mass. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}
  (hT : 0 ≤ T) (S : V →L[ℝ] H) (W : Submodule ℝ V) (P : V →L[ℝ] W)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "π₀" => projIcc 0 T hT

def HasMovingSubmoduleGraph (J : W →L[ℝ] W →L[ℝ] ℝ)
    (D : Θ → V →L[ℝ] V) (C : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
    ∃ M : G →L[ℝ] (zeroTraceTimeGraph (μ := τ) (H := W) (E := W →L[ℝ] ℝ) J 0 : Type _), ∀ g, ∀ᵐ t ∂τ,
      (M g).val.1 t = P (D (π₀ t) (g.val.1 t)) ∧ ∀ v : W,
      (M g).val.2 t v = (g.val.2 t + C (g.val.1 t)) (D (π₀ t) v.val)

include hT in
theorem exists_movingSubmoduleGraph (J : W →L[ℝ] W →L[ℝ] ℝ)
    (D : Θ → V →L[ℝ] V) (C : V →L[ℝ] V →L[ℝ] ℝ) (hd : Continuous D)
    {K : ℝ} (hk : ∀ s t : Θ, ‖D s-D t‖ ≤ K*‖(s:ℝ)-(t:ℝ)‖)
    (hpair : ∀ t u (v : W), J (P (D t u)) v = ⟪S u,S (D t v.val)⟫_ℝ)
    (hder : ∀ u v : V, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪S u,S (D (π₀ s) v)⟫_ℝ) (C u (D (π₀ t) v)) t) :
    HasMovingSubmoduleGraph hT S W P J D C :=
  exists_movingObservationGraph hT S J W.subtypeL P D C hd hk hpair hder

end DufetelleMath.Analysis
