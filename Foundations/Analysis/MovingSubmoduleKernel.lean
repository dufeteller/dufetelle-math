/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingKernelEvolution

/-! The observation takes values in a closed subspace of the graph. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}
  (hT : 0 ≤ T) (S : V →L[ℝ] H) (W : Submodule ℝ V) [CompleteSpace W] (P : V →L[ℝ] W)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "π₀" => projIcc 0 T hT

theorem zeroTrace_movingSubmoduleKernel (D : Θ → V →L[ℝ] V) (b : Θ → ℝ)
    (A : Θ → V →L[ℝ] V →L[ℝ] ℝ) (C : V →L[ℝ] V →L[ℝ] ℝ)
    (hinj : Function.Injective (S.comp W.subtypeL))
    (hd : Continuous D) (hb : Continuous b) (hpos : ∀ t, 0 ≤ b t)
    {K : ℝ} (hk : ∀ s t : Θ, ‖D s-D t‖ ≤ K*‖(s:ℝ)-(t:ℝ)‖)
    (hpair : ∀ t u (v : W), ⟪S u,S (D t v.val)⟫_ℝ = ⟪S (P (D t u)).val,S v.val⟫_ℝ)
    (hder : ∀ u v : V, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪S u,S (D (π₀ s) v)⟫_ℝ) (C u (D (π₀ t) v)) t)
    (hform : ∀ t u (v : W), A t u (D t v.val) =
      C u (D t v.val) + b t * ⟪P (D t u),v⟫_ℝ)
    (g : G) (hg : ∀ᵐ t ∂τ, ∀ v : W, (g.val.2 t + A (π₀ t) (g.val.1 t)) (D (π₀ t) v.val) = 0) :
    ∀ᵐ t ∂τ, P (D (π₀ t) (g.val.1 t)) = 0 := by
  exact zeroTrace_movingKernel hT S W.subtypeL P D b A C hinj hd hb hpos hk
    hpair hder hform g hg

end DufetelleMath.Analysis
