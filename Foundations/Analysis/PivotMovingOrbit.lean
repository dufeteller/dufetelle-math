/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotFormOrbit
import Foundations.Analysis.WholeVolumeMovingTimeGraph

/-! Evolution of a moving reference translated by a zero-trace graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : V →L[ℝ] H)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T)
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "Y" => (V →L[ℝ] ℝ)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] (Lp Y 2 τ : Type _))
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0:ℝ) T

/-- Transport a continuous moving reference plus a zero-trace graph
by the homogeneous form whenever the sum solves its equation. -/
theorem IsPivotFormFlow.moving_reference [CompleteSpace V] [CompleteSpace H]
    {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S a F)
    (p : ℝ → V) (q : ℝ → Y) (hp : Continuous p) (hq : Continuous q)
    (hpr : ∀ t ∈ Icc 0 T, J (p t-p 0) = ∫ s in 0..t, q s)
    (g : zeroTraceTimeGraph (μ := τ) J 0)
    (he : ∀ᵐ t ∂τ, ∀ z : V, (q t + g.val.2 t) z + a t (p t + g.val.1 t) z = 0)
    (t : Θ) : F 0 t (S (p 0)) = S (p t.val) + zeroTracePivotTrace hT S g t := by
  let tr : C(Θ,H) := ⟨fun t => S (p t.val) + zeroTracePivotTrace hT S g t,
    (S.continuous.comp (hp.comp continuous_subtype_val)).add (zeroTracePivotTrace hT S g).continuous⟩
  obtain ⟨u,w,_,_,hw,ht,hu,hw'⟩ :=
    exists_wholeVolume_movingTimeGraph_representatives hT S p q hp hq hpr g
  have hm := (Lp.memLp u).mono_measure
    (show τ ≤ (volume : Measure ℝ) from Measure.restrict_le_self)
  have hc := MemLp.coeFn_toLp hm
  refine IsPivotFormFlow.from_zero S a hT h (p 0) (hm.toLp u) w tr ?_ ?_ ?_ ?_ t
  · filter_upwards [hc,hw] with r hr hwr
    rw [hr]
    exact hwr
  · filter_upwards [hc,hu,hw',he] with r hr hur hwr her z
    rw [hr,hur,hwr]
    exact her z
  · filter_upwards [hc,ht] with r hr htr
    rw [hr]
    exact htr
  · change S (p 0) + zeroTracePivotTrace hT S g ⟨0,le_rfl,hT⟩ = S (p 0)
    rw [(zeroTracePivotTrace_spec hT S g).1,add_zero]

end DufetelleMath.Analysis
