/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WholeVolumeMovingTimeGraph

/-! Positivity for the sum of a continuous reference and a zero-trace solution. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure (ℝ × ℝ)} {T : ℝ} (hT : 0 ≤ T)
  (S : V →L[ℝ] Lp ℝ 2 μ)
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "Θ" => Icc (0:ℝ) T

/-- Transfer a homogeneous positivity criterion to the sum of an evolving
reference and a zero-trace energy solution. -/
theorem movingPivotOfPositivity (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (p : ℝ → V) (q : ℝ → V →L[ℝ] ℝ) (hp : Continuous p) (hq : Continuous q)
    (hpr : ∀ t ∈ Icc 0 T, J (p t-p 0) = ∫ s in 0..t, q s)
    (g : zeroTraceTimeGraph (μ := τ) J 0) (h₀ : ∀ᵐ z ∂μ, 0 ≤ S (p 0) z)
    (he : ∀ᵐ t ∂τ, ∀ v : V, (q t + g.val.2 t) v + A t (p t + g.val.1 t) v = 0)
    (positive : ∀ (u : Lp V 2 (volume : Measure ℝ)) (tr : C(Θ,Lp ℝ 2 μ))
      (w : ℝ → V →L[ℝ] ℝ), MemLp w 2 volume → StronglyMeasurable w →
      (∀ᵐ t ∂τ, J (u t-p 0) = ∫ s in 0..t, w s) →
      (∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t)) →
      (∀ᵐ t ∂τ, ∀ v : V, w t v + A t (u t) v = 0) →
      (∀ᵐ z ∂μ, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z) →
      ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ tr t z) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ S (p t.val) z + zeroTracePivotTrace hT S g t z := by
  let tr : C(Θ,Lp ℝ 2 μ) := ⟨fun t => S (p t.val) + zeroTracePivotTrace hT S g t,
    (S.continuous.comp (hp.comp continuous_subtype_val)).add (zeroTracePivotTrace hT S g).continuous⟩
  obtain ⟨u,w,hw,mw,hPr,hTr,hu,hw'⟩ :=
    exists_wholeVolume_movingTimeGraph_representatives hT S p q hp hq hpr g
  have heq : ∀ᵐ t ∂τ, ∀ v : V, w t v + A t (u t) v = 0 := by
    filter_upwards [he,hu,hw'] with t ht htU htW v
    rw [htW,htU,ht]
  have hi : ∀ᵐ z ∂μ, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z := by
    change ∀ᵐ z ∂μ, 0 ≤ (S (p 0) + zeroTracePivotTrace hT S g ⟨0,le_rfl,hT⟩) z
    rwa [(zeroTracePivotTrace_spec hT S g).1,add_zero]
  intro t
  filter_upwards [positive u tr w hw mw hPr hTr heq hi t,
    Lp.coeFn_add (S (p t.val)) (zeroTracePivotTrace hT S g t)] with z hz ha
  exact hz.trans_eq ha

end DufetelleMath.Analysis
