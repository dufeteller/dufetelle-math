/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOrbitFamily
import Foundations.Analysis.FrozenGarding
import Foundations.Analysis.FixedPivotEmbedding

/-! The evolution inverse for forms measurable on each vector,
with one upper bound valid up to the prescribed time horizon. -/

open Filter MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T T₀ : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "X" => (Lp V 2 τ)
local notation "Z" => (Lp Y 2 τ)

theorem timeSpatial_graph_budget_mono {κ k C : ℝ} (hκ : 0 < κ)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hT : T ≤ T₀) :
    max (Real.exp (k*T)/κ) (1+C*Real.exp (k*T)/κ) ≤
      max (Real.exp (k*T₀)/κ) (1+C*Real.exp (k*T₀)/κ) := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hk)
  exact max_le_max (div_le_div_of_nonneg_right he hκ.le)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) hκ.le))

/-- The input is a family of bounded forms. The output inverse solves
the equation for their actual almost-everywhere evaluations. -/
theorem exists_orbitGardingEvolutionEquiv (hT : 0 ≤ T) (hT' : T ≤ T₀)
    (S : V →L[ℝ] H) (hS : Function.Injective S)
    (A : Icc (0:ℝ) T → V →L[ℝ] Y)
    (hA : ∀ u, AEStronglyMeasurable (fun t => A (projIcc 0 T hT t) u) τ)
    {κ k C : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k) (hC : ∀ t, ‖A t‖ ≤ C)
    (hG : ∀ t u, κ*‖u‖^2 ≤ A t u u + k/2*‖S u‖^2) :
    ∃ E : zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 ≃L[ℝ] Z,
      (∀ U, E U =ᵐ[τ] fun t => U.val.2 t + A (projIcc 0 T hT t) (U.val.1 t)) ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T₀)/κ) (1+C*Real.exp (k*T₀)/κ)*‖F‖ := by
  let J := hilbertPivotMass S
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  let a := fun t => A (projIcc 0 T hT t)
  have hc : ∀ᵐ t ∂τ, ‖a t‖ ≤ C := ae_of_all _ fun t => hC _
  let B : X →L[ℝ] Z := lpOrbitFamily a hA C hc
  have hB (u : X) : B u =ᵐ[τ] fun t => a t (u t) := lpOrbitFamily_ae a hA C hc u
  have hSymm (u v : V) : J u v = J v u := real_inner_comm (S v) (S u)
  have hSelf (u : V) : J u u = ‖S u‖^2 := real_inner_self_eq_norm_sq (S u)
  have hJ (u : V) (hu : u ≠ 0) : 0 < J u u := by
    have hs : S u ≠ 0 := fun h => hu (hS (h.trans (map_zero _).symm))
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs)).trans_eq (hSelf u).symm
  have hg (t : Icc (0:ℝ) T) (u : V) : κ*‖u‖^2 ≤ A t u u + k/2*J u u := by
    rw [hSelf]; exact hG t u
  have hb : HasTimeSpatialGarding J B κ k C :=
    hasTimeSpatialGarding_of_ae J a B hB hc (ae_of_all _ fun t => hg (projIcc 0 T hT t))
  obtain ⟨E,hE,hn⟩ := exists_timeSpatialEvolutionEquiv_of_frozen hT J hJ hSymm
    (A t₀) B hκ hk (hC t₀) (hg t₀) hb
  refine ⟨E,fun U => ?_,fun F => ?_⟩
  · have he : E U = U.val.2 + B U.val.1 := DFunLike.congr_fun hE U
    rw [he]
    filter_upwards [Lp.coeFn_add U.val.2 (B U.val.1),hB U.val.1] with t ht ht'
    rw [ht,Pi.add_apply,ht']
  · exact (hn F).trans (mul_le_mul_of_nonneg_right
      (timeSpatial_graph_budget_mono hκ hk ((norm_nonneg (A t₀)).trans (hC t₀)) hT') (norm_nonneg _))

end DufetelleMath.Analysis
