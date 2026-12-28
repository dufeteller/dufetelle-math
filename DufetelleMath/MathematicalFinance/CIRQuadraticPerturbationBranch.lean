/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRQuadraticPerturbationSystem
import Foundations.Analysis.AnalyticPerturbationOfQuadratic

/-! Continuation of the augmented CIR system with marked variance and normalized flux corrections. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {A X E : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p k : X →L[ℝ] A) (L : (A × A) →L[ℝ] X) (B : (A × A) →L[ℝ] X →L[ℝ] X)

local notation "U" => (X × A × A)
local notation "P" => (E × U)
local notation "S" => cirStateVariation p k
local notation "V" => cirMarketVariation p k L
local notation "W" => cirQuadraticInteraction p k L B

/-- Preconditioned residual of the exact equations. The mark and source
may both depend on the unknown state. -/
noncomputable def cirPerturbedResidual (f : X) (h : E →L[ℝ] A) (g : P → X) (m : P → A)
    (v : P) : U :=
  v.2 - (S (f + g v) + V (h v.1 - (1+v.2.2.1)*m v) + W (h v.1,v.2) (h v.1,v.2))

variable (f : X) (h : E →L[ℝ] A) (g : (E × X × A × A) → X) (m : (E × X × A × A) → A)
local notation "F" => cirPerturbedResidual p k L B f h g m

theorem cirPerturbedResidual_eq_zero (e : E) (u : U) :
    F (e,u) = 0 ↔ IsCIRPerturbedSystem p k L B (f+g (e,u)) (h e) (m (e,u)) u := by
  unfold cirPerturbedResidual
  exact sub_eq_zero.trans (cirPerturbedSystem_fixed_iff p k L B _ _ _ _)

private theorem analyticPerturbedResidual (v : P) (hg : AnalyticAt ℝ g v)
    (hm : AnalyticAt ℝ m v) : AnalyticAt ℝ F v := by
  have hh : AnalyticAt ℝ (fun w : P => h w.1) v :=
    (h.comp (ContinuousLinearMap.fst ℝ E U)).analyticAt v
  have hz : AnalyticAt ℝ (fun w : P => w.2.2.1) v :=
    ((ContinuousLinearMap.fst ℝ A A).comp ((ContinuousLinearMap.snd ℝ X (A × A)).comp
      (ContinuousLinearMap.snd ℝ E U))).analyticAt v
  have hc : AnalyticAt ℝ (fun w : P => h w.1 - (1+w.2.2.1)*m w) v :=
    hh.sub ((analyticAt_const.add hz).mul hm)
  have he : AnalyticAt ℝ (fun w : P => (h w.1,w.2)) v := hh.prod analyticAt_snd
  have ha := ((S).analyticAt (f + g v)).comp (f := fun w => f + g w) (analyticAt_const.add hg)
  have hb := ((V).analyticAt _).comp hc
  have hd := ((W).analyticAt_bilinear _).comp₂ he he
  exact analyticAt_snd.sub ((ha.add hb).add hd)

variable [CompleteSpace A] [CompleteSpace X] {M K N r d δ : ℝ}

/-- The radius conditions are exactly those of the unperturbed quadratic
system. The parameter neighborhood may shrink. Local uniqueness holds
jointly in the state and the two scalar increments. -/
theorem exists_analytic_cirPerturbedSystem
    (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hL : ‖L‖ ≤ K) (hB : ‖B‖ ≤ N)
    (hr : IsCIRQuadraticRadius M K N r d δ) (hf : ‖f‖ ≤ δ)
    (hg : ∀ u, AnalyticAt ℝ g (0,u)) (hm : ∀ u, AnalyticAt ℝ m (0,u))
    (hg₀ : ∀ u, g (0,u) = 0) (hm₀ : ∀ u, m (0,u) = 0) :
    ∃ u : E → U, AnalyticAt ℝ u 0 ∧
      (∀ᶠ e in 𝓝 (0 : E), u e ∈ ball (0 : U) r ∧
        IsCIRPerturbedSystem p k L B (f+g (e,u e)) (h e) (m (e,u e)) (u e)) ∧
      (∀ᶠ v in 𝓝 ((0 : E),u 0), IsCIRPerturbedSystem p k L B (f+g v) (h v.1) (m v) v.2 →
        v.2 = u v.1) ∧
      ∀ x ∈ closedBall (0 : U) r, IsCIRQuadraticSolution p k L B f 0 x → x = u 0 := by
  have hi := (norm_nonneg p).trans hp
  have hs : 0 ≤ cirStateVariationBudget M := by unfold cirStateVariationBudget; positivity
  have ht := (norm_cirStateVariation_le p k hp hk f).trans
    ((mul_le_mul_of_nonneg_left hf hs).trans hr.forcing)
  have hs₀ (x : U) : F (0,x) = x - (S f + W (0,x) (0,x)) := by
    simp only [cirPerturbedResidual,hg₀,hm₀,map_zero,mul_zero,sub_zero,add_zero]
  obtain ⟨u,ha,he,hu,h₀⟩ := exists_analyticPerturbationOfQuadratic V W
    (norm_cirMarketVariation_le p k L hp hk hL) (norm_cirQuadraticInteraction_le p k L B hp hk hL hB)
    hr.state_pos hr.interaction hr.market_pos hr.market_le hr.market _ ht F hs₀
    (fun x _ => analyticPerturbedResidual p k L B f h g m (0,x) (hg x) (hm x))
  have eq := cirPerturbedResidual_eq_zero p k L B f h g m
  refine ⟨u,ha,he.mono fun e he' => ⟨he'.1,(eq e (u e)).mp he'.2⟩,
    hu.mono fun v hv h' => hv ((eq v.1 v.2).mpr h'),?_⟩
  intro x hx hx'
  refine h₀ x hx ?_
  rw [hs₀,sub_eq_zero]
  simpa only [map_zero,add_zero] using (cirQuadraticInteraction_fixed_iff p k L B f 0 x).mpr hx'

end DufetelleMath.MathematicalFinance.BanachLSV
