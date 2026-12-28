/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MovingTestGraph

/-! A moving observation as a bounded map on zero-trace time graphs.
A scalar derivative on each test is sufficient. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {T : ℝ}
  (hT : 0 ≤ T) (S : V →L[ℝ] H) (J : W →L[ℝ] W →L[ℝ] ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "G₀" => zeroTraceTimeGraph (μ := τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "X" => Lp W 2 τ
local notation "Y" => Lp (W →L[ℝ] ℝ) 2 τ

section Action
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def compactTimeAction (A : Θ → E →L[ℝ] F) (hA : Continuous A) :
    Lp E 2 τ →L[ℝ] Lp F 2 τ :=
  lpTopOperatorFamily τ 2 (boundedBochnerTimePath hT ⟨A,hA⟩)

theorem compactTimeAction_ae (A : Θ → E →L[ℝ] F) (hA : Continuous A) (u : Lp E 2 τ) :
    compactTimeAction hT A hA u =ᵐ[τ] fun t => A (π₀ t) (u t) := by
  let a : C(Θ,E →L[ℝ] F) := ⟨A,hA⟩
  let f := boundedBochnerTimePath hT a
  exact (lpTopOperatorFamily_ae f u).trans ((boundedBochnerTimePath_ae hT a).mono
    (fun t ht => DFunLike.congr_fun ht (u t)))
end Action

variable (i : W →L[ℝ] V) (P : V →L[ℝ] W)
    (D : Icc (0:ℝ) T → V →L[ℝ] V) (C : V →L[ℝ] V →L[ℝ] ℝ)

include hT in
theorem exists_movingObservationGraph (hd : Continuous D)
    {K : ℝ} (hk : ∀ s t : Θ, ‖D s-D t‖ ≤ K*‖(s:ℝ)-(t:ℝ)‖)
    (hpair : ∀ t u v, J (P (D t u)) v = ⟪S u,S (D t (i v))⟫_ℝ)
    (hder : ∀ u v : V, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪S u,S (D (π₀ s) v)⟫_ℝ) (C u (D (π₀ t) v)) t) :
    ∃ M : G →L[ℝ] G₀, ∀ g, ∀ᵐ t ∂τ,
      (M g).val.1 t = P (D (π₀ t) (g.val.1 t)) ∧ ∀ v,
      (M g).val.2 t v = (g.val.2 t + C (g.val.1 t)) (D (π₀ t) (i v)) := by
  let a (t : Θ) := P.comp (D t)
  let q (t : Θ) := (ContinuousLinearMap.compL ℝ W V ℝ).flip ((D t).comp i)
  have ha : Continuous a := (continuous_const (y := P)).clm_comp hd
  have hq : Continuous q := (ContinuousLinearMap.compL ℝ W V ℝ).flip.continuous.comp
    (hd.clm_comp (continuous_const (y := i)))
  let s := (ContinuousLinearMap.fst ℝ (Lp V 2 τ) (Lp (V →L[ℝ] ℝ) 2 τ)).comp (G).subtypeL
  let r := (ContinuousLinearMap.snd ℝ (Lp V 2 τ) (Lp (V →L[ℝ] ℝ) 2 τ)).comp (G).subtypeL
  let x := (compactTimeAction hT a ha).comp s
  let w := (compactTimeAction hT q hq).comp (r + (C.compLpL 2 τ).comp s)
  have hx (g : G) : x g =ᵐ[τ] fun t => a (π₀ t) (g.val.1 t) :=
    compactTimeAction_ae hT a ha g.val.1
  have hw (g : G) : ∀ᵐ t ∂τ, ∀ v, w g t v =
      (g.val.2 t + C (g.val.1 t)) (D (π₀ t) (i v)) := by
    filter_upwards [compactTimeAction_ae hT q hq (g.val.2 + C.compLpL 2 τ g.val.1),
      Lp.coeFn_add g.val.2 (C.compLpL 2 τ g.val.1),C.coeFn_compLpL g.val.1] with t h₁ h₂ h₃
    change w g t = _ at h₁
    rw [h₁,h₂,Pi.add_apply,h₃]
    exact fun _ => rfl
  have hmem (g : G) : (x g,w g) ∈ G₀ := by
    refine mem_zeroTraceTimeGraph_of_moving_tests hT S J g
      (fun v t => D (π₀ t) (i v)) (x g) (w g) ?_ ?_ ?_ ?_
    · filter_upwards [hx g] with t h
      rw [h]
      exact hpair _ _
    · exact fun v => ((hd.comp continuous_projIcc).clm_apply continuous_const).continuousOn
    · exact fun v => compactTest_lipschitz hT S D hk (i v)
    · intro v
      have he : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hw g,he] with t h hi
      rw [h v,add_apply,add_sub_cancel_left]
      exact hder _ _ t hi
  refine ⟨(x.prod w).codRestrict G₀ hmem,fun g => ?_⟩
  exact (hx g).and (hw g)

end DufetelleMath.Analysis
