/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRQuadraticRadius
import DufetelleMath.MathematicalFinance.CIRUniformScalarRoots

/-! Elimination of the auxiliary scalar fields and uniqueness in the state alone. -/

open Metric
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {Y Ω X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PointwiseBanachAlgebraData Y Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "U" => (X × A × A)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable (p k : X →L[ℝ] (PointwiseBanachAlgebra D)) (L : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X) (B : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X →L[ℝ] X)

/-- The auxiliary fields are increments of the actual positive profiles. -/
def IsCIRPositivePair (h : A) (x : X) (v : A × A) : Prop :=
  ∀ t : Ω, let q := (1+ev t h)*(1+ev t (p x))/(1+ev t (k x)); 0 < q ∧ ev t (1+v.1) = q ∧ ev t (1+v.2) = Real.sqrt q

/-- A fixed point in the state space with no radius condition on the auxiliary fields. -/
def IsCIRPositiveFixedPoint (f : X) (h : A) (x : X) : Prop :=
  ∃ v : A × A, IsCIRPositivePair D p k h x v ∧
    x = f + L (v - cirPriceVariation (p x - k x)) + B v x

theorem IsCIRPositivePair.unique {h : A} {x : X} {v u : A × A}
    (hv : IsCIRPositivePair D p k h x v) (hu : IsCIRPositivePair D p k h x u) : v = u := by
  apply Prod.ext
  · apply add_left_cancel (a := (1 : A))
    exact PointwiseBanachAlgebra.ext_eval (fun t => (hv t).2.1.trans (hu t).2.1.symm)
  · apply add_left_cancel (a := (1 : A))
    exact PointwiseBanachAlgebra.ext_eval (fun t => (hv t).2.2.trans (hu t).2.2.symm)

variable [CompleteSpace Y] {M K N r d δ : ℝ}

omit [CompleteSpace Y] in
private theorem moment_half (hp : ‖p‖ ≤ M) (hr : IsCIRQuadraticRadius M K N r d δ)
    {x : X} (hx : ‖x‖ ≤ r) : ‖p x‖ ≤ 1/2 :=
  (p.le_opNorm x).trans ((mul_le_mul hp hx (norm_nonneg _) ((norm_nonneg p).trans hp)).trans hr.moments)

theorem IsCIRQuadraticSolution.positivePair (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (hr : IsCIRQuadraticRadius M K N r d δ) {f : X} {h : A} {u : U}
    (hh : h ∈ closedBall (0 : A) d) (hu : u ∈ closedBall (0 : U) r)
    (he : IsCIRQuadraticSolution p k L B f h u) : IsCIRPositivePair D p k h u.1 u.2 := by
  have hn := mem_closedBall_zero_iff.mp hu
  have hx := (norm_fst_le u).trans hn
  have hw := ((norm_snd_le u.2).trans (norm_snd_le u)).trans hn
  exact (uniformScalarRoots_iff D
    ((mem_closedBall_zero_iff.mp hh).trans (hr.market_le.trans hr.half))
    (moment_half D p hp hr hx) (moment_half D k hk hr hx) (hw.trans hr.half)).mp he.2

variable [CompleteSpace X]

private theorem zeroNormBound {G : Type*} [NormedAddCommGroup G] {c : ℝ} (hc : 0 ≤ c) :
    ‖(0 : G)‖ ≤ c := by rw [norm_zero]; exact hc

/-- At fixed state, solve the two scalar equations with zero feedback and
use pointwise uniqueness. This bounds every positive realization, even when
no a priori bound on the norm of the square root was supplied. -/
theorem IsCIRPositivePair.norm_le (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hr : IsCIRQuadraticRadius M K N r d δ) {h : A} {x : X} {v : A × A}
    (hh : h ∈ closedBall (0 : A) d) (hx : ‖x‖ ≤ δ)
    (hv : IsCIRPositivePair D p k h x v) : ‖(x,v)‖ ≤ r := by
  obtain ⟨u,_,hu⟩ := exists_analytic_cirQuadraticSolution p k 0 0 hp hk
    (zeroNormBound (G := (A × A) →L[ℝ] X) hK)
    (zeroNormBound (G := (A × A) →L[ℝ] X →L[ℝ] X) hN) hr x hx
  obtain ⟨hb,he,_⟩ := hu h hh
  have h₀ : (u h).1 = x := by simpa only [zero_apply, add_zero] using he.1
  have he' := IsCIRQuadraticSolution.positivePair D p k 0 0 hp hk hr hh hb he
  rw [h₀] at he'
  have hv' := IsCIRPositivePair.unique D p k hv he'
  rw [hv',← h₀]
  exact mem_closedBall_zero_iff.mp hb

/-- The larger neighborhood controls scalar reconstruction at a fixed state.
The smaller one is the ball where uniqueness is stated for the state alone. -/
def IsCIRBranchRadius (M K N r d δ : ℝ) : Prop :=
  IsCIRQuadraticRadius M K N r d δ ∧
  ∃ R D Δ, IsCIRQuadraticRadius M K N R D Δ ∧ r ≤ Δ ∧ r ≤ R ∧ d ≤ D ∧ δ ≤ Δ

theorem exists_cirBranchRadius {ε : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hε : 0 < ε) : ∃ r d δ, IsCIRBranchRadius M K N r d δ ∧ r ≤ ε := by
  obtain ⟨R,D,Δ,h₁,hR⟩ := exists_cirQuadraticRadius hM hK hN hε
  obtain ⟨r,d,δ,h₂,hr⟩ := exists_cirQuadraticRadius hM hK hN (lt_min h₁.market_pos h₁.forcing_pos)
  have hD := hr.trans (min_le_left _ _)
  have hΔ := hr.trans (min_le_right _ _)
  have hδ : δ ≤ Δ := by
    have hh := h₂.forcing
    unfold cirStateVariationBudget at hh
    linarith [h₂.forcing_pos,mul_nonneg hM h₂.forcing_pos.le]
  exact ⟨r,d,δ,⟨h₂,R,D,Δ,h₁,hΔ,hD.trans h₁.market_le,h₂.market_le.trans hD,hδ⟩,
    hD.trans (h₁.market_le.trans hR)⟩

/-- State uniqueness and analytic dependence with positive relative multipliers. -/
def HasCIRPositiveBranch (f : X) (r d : ℝ) : Prop :=
  ∃ u : A → X, AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ h ∈ closedBall (0 : A) d,
    u h ∈ closedBall (0 : X) r ∧ IsCIRPositiveFixedPoint D p k L B f h (u h) ∧
      ∀ x ∈ closedBall (0 : X) r, IsCIRPositiveFixedPoint D p k L B f h x → x = u h

theorem hasCIRPositiveBranch (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hL : ‖L‖ ≤ K)
    (hB : ‖B‖ ≤ N) (hr : IsCIRBranchRadius M K N r d δ) (f : X) (hf : ‖f‖ ≤ δ) :
    HasCIRPositiveBranch D p k L B f r d := by
  obtain ⟨h₀,R,D₀,Δ,h₁,hrΔ,hrR,hdD,hδ⟩ := hr
  obtain ⟨u,ha,hu⟩ := exists_analytic_cirQuadraticSolution p k L B hp hk hL hB h₀ f hf
  obtain ⟨w,_,hw⟩ := exists_analytic_cirQuadraticSolution p k L B hp hk hL hB h₁ f (hf.trans hδ)
  refine ⟨fun h => (u h).1,fun h hh => (ContinuousLinearMap.fst ℝ X (A × A) |>.analyticAt (u h)).comp
    (ha h hh),fun h hh => ?_⟩
  obtain ⟨hb,he,_⟩ := hu h hh
  have hn := mem_closedBall_zero_iff.mp hb
  have ht := IsCIRQuadraticSolution.positivePair D p k L B hp hk h₀ hh hb he
  refine ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le _).trans hn),⟨(u h).2,ht,he.1⟩,?_⟩
  rintro x hx ⟨v,hv,ex⟩
  have hh' := closedBall_subset_closedBall hdD hh
  have heq := (hw h hh').2.2
  have eu := heq (u h) (closedBall_subset_closedBall hrR hb) he
  have hvb := IsCIRPositivePair.norm_le D p k hp hk ((norm_nonneg L).trans hL)
    ((norm_nonneg B).trans hB) h₁ hh' ((mem_closedBall_zero_iff.mp hx).trans hrΔ) hv
  have hv' := heq (x,v) (mem_closedBall_zero_iff.mpr hvb) ⟨ex,uniformScalarRoots_of_eval D hv⟩
  exact congrArg Prod.fst (hv'.trans eu.symm)

end DufetelleMath.MathematicalFinance.BanachLSV
