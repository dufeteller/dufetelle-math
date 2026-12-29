/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingTestGraph

/-! A symmetric moving test identifies the observed trajectories for every time, including the endpoints. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

open InnerProductSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "V'" => (V →L[ℝ] ℝ)

local notation "Tr[" g "]" => zeroTracePivotTrace hT S g

/-- Symmetry on the energy domain passes to every continuous time trace.
There is no exceptional set of dates in this conclusion. -/
theorem zeroTrace_movingTest_inner (D : Θ → V →L[ℝ] V)
    (hd : Continuous D) (hs : ∀ t u v, ⟪S (D t u),S v⟫_ℝ = ⟪S u,S (D t v)⟫_ℝ)
    (g w : G) (he : ∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t)) (v : V) (t : Θ) :
    ⟪S v,Tr[w] t⟫_ℝ = ⟪S (D t v),Tr[g] t⟫_ℝ := by
  let M := innerSL ℝ (S v)
  let A := M.comp S
  let p : C(Θ,ℝ) := ⟨fun t => M (Tr[w] t),M.continuous.comp (Tr[w]).continuous⟩
  let q : C(Θ,ℝ) := ⟨fun t => ⟪S (D t v),Tr[g] t⟫_ℝ,
    (S.continuous.comp (hd.clm_apply continuous_const)).inner (Tr[g]).continuous⟩
  have hw := zeroTracePivotTrace_spec hT S w
  have hg := zeroTracePivotTrace_spec hT S g
  have hp := (mem_timeContinuousImageGraph_iff hT S (Tr[w]) w.val.1).mp hw.2.1
  have hq := (mem_timeContinuousImageGraph_iff hT S (Tr[g]) g.val.1).mp hg.2.1
  have hp' : (p,w.val.1) ∈ timeContinuousImageGraph hT A :=
    (mem_timeContinuousImageGraph_iff hT A p w.val.1).mpr (hp.mono fun _ hx => congrArg M hx)
  have hq' : (q,w.val.1) ∈ timeContinuousImageGraph hT A := by
    refine (mem_timeContinuousImageGraph_iff hT A q w.val.1).mpr ?_
    filter_upwards [hq,he,ae_restrict_mem measurableSet_Ioc] with r hr h₁ h₂
    have hi := Ioc_subset_Icc_self h₂
    have hc := (clampTimeInterval_apply_of_mem hT hi).trans (projIcc_of_mem hT hi).symm
    change ⟪S (D (clampTimeInterval hT r) v),Tr[g] (clampTimeInterval hT r)⟫_ℝ = ⟪S v,S (w.val.1 r)⟫_ℝ
    rw [hr,h₁,hc,hs]
  have h₀ : p ⟨0,le_rfl,hT⟩ = 0 := (congrArg M hw.1).trans (map_zero M)
  have h₁ : q ⟨0,le_rfl,hT⟩ = 0 := by
    change ⟪_,Tr[g] ⟨0,le_rfl,hT⟩⟫_ℝ = 0
    rw [hg.1,inner_zero_right]
  exact congrArg (fun f : C(Θ,ℝ) => f t) (continuousPivotTrace_unique hT A w.val.1 p q h₀ h₁ hp' hq')

private theorem trace_test_ext {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : V → H} (hd : DenseRange S) {x y : H}
    (h : ∀ v, ⟪S v,x⟫_ℝ = ⟪S v,y⟫_ℝ) : x = y := by
  have he : (fun z : H => ⟪z,x⟫_ℝ) = fun z : H => ⟪z,y⟫_ℝ :=
    hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext h)
  exact ext_inner_left ℝ fun z => congrFun he z

/-- For dense pivot embedding, symmetry and intertwining on the energy domain
identify the inverse transform of every time trace. -/
theorem zeroTrace_movingTest_trace (D : Θ → V →L[ℝ] V) (E : Θ → H →L[ℝ] H)
    (hr : DenseRange S) (hd : Continuous D)
    (hs : ∀ t u v, ⟪S (D t u),S v⟫_ℝ = ⟪S u,S (D t v)⟫_ℝ)
    (ha : ∀ t u v, ⟪u,E t v⟫_ℝ = ⟪E t u,v⟫_ℝ)
    (hc : ∀ t u, S (D t u) = E t (S u)) (g w : G)
    (he : ∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t)) (t : Θ) :
    Tr[w] t = E t (Tr[g] t) := by
  apply trace_test_ext hr
  intro v
  refine (zeroTrace_movingTest_inner hT S D hd hs g w he v t).trans ?_
  rw [hc,ha]

end DufetelleMath.Analysis
