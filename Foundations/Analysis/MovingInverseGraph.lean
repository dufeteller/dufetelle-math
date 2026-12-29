/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingTestGraph

/-! A symmetric moving operator on time graphs with its exact dual derivative. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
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

/-- Pull a zero-initial graph through a symmetric time-dependent operator.
The derivative correction is evaluated on the very same moving test. -/
theorem exists_movingTestGraph (D : Θ → V →L[ℝ] V) (C : V →L[ℝ] V')
    (hd : Continuous D) {K : ℝ} (hk : ∀ s t : Θ, ‖D s-D t‖ ≤ K*‖(s:ℝ)-(t:ℝ)‖)
    (hs : ∀ t u v, ⟪S (D t u),S v⟫_ℝ = ⟪S u,S (D t v)⟫_ℝ)
    (hder : ∀ u v : V, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪S u,S (D (π₀ s) v)⟫_ℝ) (C u (D (π₀ t) v)) t)
    (g : G) : ∃ w : G, ∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t) ∧
      ∀ v, w.val.2 t v = (g.val.2 t + C (g.val.1 t)) (D (π₀ t) v) := by
  let A : C(Θ,V →L[ℝ] V) := ⟨D,hd⟩
  let B : C(Θ,V' →L[ℝ] V') := ⟨fun t => (ContinuousLinearMap.compL ℝ V V ℝ).flip (D t),
    (ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp hd⟩
  let F := boundedBochnerTimePath hT A
  let L := boundedBochnerTimePath (X:=V' →L[ℝ] V') hT B
  let x := lpTopOperatorFamily τ 2 F g.val.1
  let a := C.compLpL 2 τ g.val.1
  let y := lpTopOperatorFamily τ 2 L (g.val.2 + a)
  have hx : ∀ᵐ t ∂τ, x t = D (π₀ t) (g.val.1 t) := by
    filter_upwards [lpTopOperatorFamily_ae F g.val.1,boundedBochnerTimePath_ae hT A] with t he ht
    exact he.trans (congrArg (fun l : V →L[ℝ] V => l (g.val.1 t)) ht)
  have hy : ∀ᵐ t ∂τ, ∀ v, y t v = (g.val.2 t + C (g.val.1 t)) (D (π₀ t) v) := by
    filter_upwards [lpTopOperatorFamily_ae L (g.val.2+a),boundedBochnerTimePath_ae (X:=V' →L[ℝ] V') hT B,
      Lp.coeFn_add g.val.2 a,C.coeFn_compLpL g.val.1] with t he ht h₀ h₁ v
    change L t = B (π₀ t) at ht
    unfold y
    rw [he,ht,h₀,Pi.add_apply,show a t = _ from h₁]
    rfl
  suffices hh : (x,y) ∈ G from ⟨⟨(x,y),hh⟩,hx.and hy⟩
  let p (v : V) (s : ℝ) := D (π₀ s) v
  refine mem_zeroTraceTimeGraph_of_moving_tests hT S J g p x y ?_ ?_ ?_ ?_
  · filter_upwards [hx] with t he v
    rw [he,hilbertPivotMass_apply]
    exact hs _ _ _
  · intro v
    exact ((hd.comp continuous_projIcc).clm_apply continuous_const).continuousOn
  · exact compactTest_lipschitz hT S D hk
  intro v
  have hi : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hy,hi] with t he ht
  rw [he,add_apply,add_sub_cancel_left]
  exact hder _ _ t ht

end DufetelleMath.Analysis
