/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeSpatialContinuation
import Foundations.Analysis.FixedPivotGalerkinExistence

/-! Continuation from one frozen form. Only the starting problem
requires a continuous path in the operator norm. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] {T : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "X" => (Lp V 2 τ)
local notation "Z" => (Lp Y 2 τ)

theorem hasTimeSpatialGarding_of_ae [NormedSpace ℝ V]
    (J : V →L[ℝ] Y) (A : ℝ → V →L[ℝ] Y) (B : X →L[ℝ] Z)
    (hB : ∀ u, B u =ᵐ[τ] fun t => A t (u t))
    {κ k C : ℝ} (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ A t u u + k/2*J u u) :
    HasTimeSpatialGarding J B κ k C := by
  constructor
  · intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hB u,hC] with t ht hc
    rw [ht]
    exact (A t).le_of_opNorm_le hc (u t)
  · intro u
    filter_upwards [hB u,hG] with t ht hg
    rw [ht]
    exact hg (u t)

variable [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]

theorem exists_timeSpatialEvolutionEquiv_of_frozen (hT : 0 ≤ T)
    (J : V →L[ℝ] Y) (hJ : ∀ u, u ≠ 0 → 0 < J u u)
    (hSymm : ∀ u v, J u v = J v u) (A : V →L[ℝ] Y)
    (B : X →L[ℝ] Z) {κ k C : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hC : ‖A‖ ≤ C) (hG : ∀ u, κ*‖u‖^2 ≤ A u u + k/2*J u u)
    (hB : HasTimeSpatialGarding J B κ k C) :
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Z,
      E.toContinuousLinearMap = timeSpatialEvolution J B ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+C*Real.exp (k*T)/κ)*‖F‖ := by
  have hc : 0 ≤ C := (norm_nonneg A).trans hC
  let c : ℝ≥0 := ⟨C,hc⟩
  let a := fun _ : ℝ => A
  have ma : AEStronglyMeasurable a τ := aestronglyMeasurable_const
  have ha : ∀ᵐ t ∂τ, ‖a t‖ ≤ c := ae_of_all _ (fun _ => hC)
  let A₀ := lpOperatorFamily (p := 2) a ma c ha
  have hg₀ : HasTimeSpatialGarding J A₀ κ k C :=
    hasTimeSpatialGarding_of_ae J a A₀ (lpOperatorFamily_coe a ma c ha)
      ha (ae_of_all _ fun _ => hG)
  have hp (u : V) : 0 ≤ J u u := by
    by_cases h : u = 0
    · simp [h]
    · exact (hJ u h).le
  refine exists_timeSpatialEvolutionEquiv_of_start J hSymm hp A₀ B hκ hk hc hg₀ hB ?_
  let a₀ := ContinuousMap.const (Icc (0:ℝ) T) A
  obtain ⟨E,hE,_⟩ := exists_zeroTraceEvolutionEquiv_of_continuous_garding
    hT J hJ hSymm a₀ ma c ha hκ hk (fun _ => hG)
  exact ⟨E,hE⟩

end DufetelleMath.Analysis
