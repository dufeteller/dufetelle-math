/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FixedPivotGalerkinExistence

/-! Evolution with a mass form pulled back through an injective pivot map. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pull back the Hilbert mass pairing to the form domain. -/
noncomputable def hilbertPivotMass (S : V →L[ℝ] H) : V →L[ℝ] V →L[ℝ] ℝ :=
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  (((ContinuousLinearMap.compL ℝ V H ℝ).flip S).comp I).comp S

@[simp]
theorem hilbertPivotMass_apply (S : V →L[ℝ] H) (u v : V) :
    hilbertPivotMass S u v = ⟪S u,S v⟫_ℝ := rfl

/-- A continuous family of Gårding forms has a bounded inverse for
the evolution attached to an injectively embedded Hilbert pivot. -/
theorem exists_zeroTraceEvolutionEquiv_of_injectivePivot
    [CompleteSpace V] [SeparableSpace V]
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H) (hS : Function.Injective S)
    (A : C(Icc (0 : ℝ) T, V →L[ℝ] V →L[ℝ] ℝ))
    (hA : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t)) (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A (projIcc 0 T hT t)‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u, κ*‖u‖^2 ≤ A t u u+k/2*‖S u‖^2) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ E : zeroTraceTimeGraph (μ := μ) (hilbertPivotMass S) 0 ≃L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ,
      E.toContinuousLinearMap =
        zeroTraceEvolutionOperator (hilbertPivotMass S) (fun t => A (projIcc 0 T hT t)) hA C hC ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ) * ‖F‖ := by
  intro μ
  let J := hilbertPivotMass S
  have hSymm (u v : V) : J u v = J v u := real_inner_comm (S v) (S u)
  have hSelf (u : V) : J u u = ‖S u‖^2 := real_inner_self_eq_norm_sq (S u)
  have hJ (u : V) (hu : u ≠ 0) : 0 < J u u := by
    have hs : S u ≠ 0 := fun h => hu (hS (h.trans (map_zero _).symm))
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs)).trans_eq (hSelf u).symm
  have hG' (t : Icc (0 : ℝ) T) (u : V) : κ*‖u‖^2 ≤ A t u u+k/2*J u u :=
    (hG t u).trans_eq (congrArg (fun z : ℝ => A t u u+k/2*z) (hSelf u)).symm
  exact exists_zeroTraceEvolutionEquiv_of_continuous_garding hT J hJ hSymm A hA C hC hκ hk hG'

end DufetelleMath.Analysis
