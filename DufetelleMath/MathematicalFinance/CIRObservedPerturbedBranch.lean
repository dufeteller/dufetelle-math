/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedSourceBranch
import DufetelleMath.MathematicalFinance.CIRObservedSourceBranch
import DufetelleMath.MathematicalFinance.CIRMarkedMomentReconstruction
import DufetelleMath.MathematicalFinance.CIRAnalyticSourceCorrection
import DufetelleMath.MathematicalFinance.CIRScalarPairStateSource

/-! Composition of the observed operators in the marked fixed point. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y E J Ω κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (ν rate T : ℝ)
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)

local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Θ" => Icc (0 : ℝ) T

variable (k₀ : κ) (p : ∀ j : ℤ, Icc (0 : ℝ) T → κ → Z → W[j])
    (a b : ∀ j : ℤ, Icc (0 : ℝ) T → κ → X → W[j]) (K L : ℝ)
    (v : ∀ j : ℤ, Icc (0 : ℝ) T → X → Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false))
    (e : J → Icc (0 : ℝ) T → ℝ × ℝ → ℝ) (φ : E →L[ℝ] J) (C R₀ : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)
    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r : ℝ)
    (W₀ : E → Z → Z → X → Y → Prop)

local notation "A" => PointwiseBanachAlgebra D

/-- All operator witnesses are shared between the normalized equation,
its analytic state branch and the physical observations. -/
def HasObservedPerturbedBranch : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  letI := η.1
  letI := η.2
  ∃ (P Q : X →L[ℝ] Z) (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y)
    (I : Y →L[ℝ] X) (m : J × X → Z) (G : E × (Z × Z) × X → Y),
    ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧ ‖S‖ ≤ M ∧ ‖B‖ ≤ N ∧ ‖I‖ ≤ H ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    (∀ z w, R z w (S (z,w))) ∧ (∀ z w x, V z w x (B (z,w) x)) ∧ (∀ y, U y (I y)) ∧
    (∀ j' x, ‖m (j',x)‖ ≤ C*R₀*‖j'‖ + C*‖j'‖*‖x‖) ∧
    (∀ j' x i t, ∀ᵐ y : ℝ ∂volume, p i t k₀ (m (j',x)) y =
      ∫ w, (rate*w/ν)*e j' t (y,w)*(1 + v i t x (y,w)) ∂gammaMeasure ν rate) ∧
    (∀ᶠ u in 𝓝 (0 : E), ∀ z w x, W₀ u z w x (G (u,(z,w),x))) ∧
    HasCIRMarkedSourceBranch D P Q S B (-I) (if stationary then S (D.one,D.one) else 0)
      (ContinuousLinearMap.fst ℝ A E) (fun u => G (u.1.2,u.2)) (fun w => m (φ w.1.2,w.2)) r

theorem hasObservedPerturbedBranch [hc : letI := δ.1; CompleteSpace Z] [hx : CompleteNormedState σ]
    (d ε : ℝ)
    (hr : IsCIRQuadraticRadius ((@PointwiseBanachAlgebraData.bound Z Ω δ.1 δ.2 D : ℝ)*max K L) (H*M) (H*N) r d ε)
    (hp : HasBoundedLinearMomentTraces σ δ p a K) (hk : HasBoundedLinearMomentTraces σ δ p b L)
    (hm : HasCIRMarkedMoment ν rate T σ δ (fun i t => p i t k₀) v e C R₀)
    (hS : HasBoundedScalarPairSource δ η R M)
    (hB : HasBoundedScalarPairStateSource δ σ η V N)
    (hI : HasBoundedStateSolutionMap η σ U H)
    (hG : HasAnalyticSourceCorrection δ σ η W₀)
    (hf : letI := δ.1; letI := δ.2; letI := η.1; stationary = true → ∀ y, R D.one D.one y → H*‖y‖ ≤ ε) :
    HasObservedPerturbedBranch ν rate T σ δ η D k₀ p a b K L v e φ C R₀ R V M N U H stationary r W₀ := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  let _ : CompleteSpace X := hx
  obtain ⟨P,hP,ep⟩ := hp
  obtain ⟨Q,hQ,eq⟩ := hk
  obtain ⟨S,hS,es⟩ := hS
  obtain ⟨B,hB,eb⟩ := hB
  obtain ⟨I,hI,ei⟩ := hI
  obtain ⟨l,F,hl,hF,ha,eh⟩ := hm
  obtain ⟨g,hg,h₀,eg⟩ := hG
  let m (w : J × X) := l w.1 + F w.1 w.2
  let G (u : E × (Z × Z) × X) := g u.1 u.2.1 u.2.2
  refine ⟨P,Q,S,B,I,m,G,hP,hQ,hS,hB,hI,ep,eq,es,eb,ei,?_,eh,eg,?_⟩
  · intro j' x
    exact (norm_add_le _ _).trans (add_le_add (l.le_of_opNorm_le hl j')
      ((F j').le_of_opNorm_le (F.le_of_opNorm_le hF j') x))
  · refine hasCIRMarkedSourceBranch D P Q S B (-I) _
      (ContinuousLinearMap.fst ℝ A E) (fun u => G (u.1.2,u.2)) (fun w => m (φ w.1.2,w.2))
      (hP.trans (le_max_left K L)) (hQ.trans (le_max_right K L)) hS hB
      (by simpa only [norm_neg] using hI) hr ?_ ?_ ?_ ?_ ?_
    · split
      · exact hf (by assumption) _ (es _ _)
      · rw [norm_zero,mul_zero]
        exact hr.forcing_pos.le
    · intro z x
      exact (hg z x).comp (x := ((0 : A × E),z,x)) (f := fun u : (A × E) × (Z × Z) × X => (u.1.2,u.2))
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    · intro x
      exact (ha (φ 0,x)).comp (x := ((0 : A × E),x)) (f := fun w : (A × E) × X => (φ w.1.2,w.2))
        (((φ.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd)
    · exact h₀
    · intro x
      change l (φ 0) + F (φ 0) x = 0
      simp

end DufetelleMath.MathematicalFinance
