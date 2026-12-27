/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedSignedState

/-! Additional properties on every fixed point in the original uniqueness ball. -/

open Metric
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)

    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r d : ℝ)

    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → Ω → ℝ) (A ε : ℝ)

/-- Preserve the actual solution relation and all its uniqueness and
analyticity assertions while recording properties of every solution. -/
def HasObservedMarketBranchWith (Good : E → X → Prop) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  letI := η.1
  letI := η.2
  ∃ (P Q : X →L[ℝ] Z) (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)
      (J : E →L[ℝ] PointwiseBanachAlgebra D),
    ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧ ‖S‖ ≤ M ∧ ‖B‖ ≤ N ∧ ‖T‖ ≤ H ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    (∀ z w, R z w (S (z,w))) ∧ (∀ z w x, V z w x (B (z,w) x)) ∧ (∀ y, U y (T y)) ∧
    ‖J‖ ≤ A ∧ (∀ w t, PointwiseBanachAlgebra.evalAlgHom t (J w) = m w t) ∧
    HasCIRSourceBranch D P Q S B (-T) (if stationary then S (D.one,D.one) else 0) r d ∧
    HasAnalyticSolutionBranch
      (fun w => IsCIRSourceFixedPoint D P Q S B (-T) (if stationary then S (D.one,D.one) else 0) (J w)) r ε ∧
    ∀ w ∈ closedBall (0 : E) ε, ∀ x ∈ closedBall (0 : X) r,
      IsCIRSourceFixedPoint D P Q S B (-T) (if stationary then S (D.one,D.one) else 0) (J w) x → Good w x

theorem HasObservedMarketBranchWith.mono {Good Good' : E → X → Prop}
    (h : HasObservedMarketBranchWith σ δ η D p a b K L R V M N U H stationary r d m A ε Good)
    (imp : ∀ w x, Good w x → Good' w x) :
    HasObservedMarketBranchWith σ δ η D p a b K L R V M N U H stationary r d m A ε Good' := by
  obtain ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,hu,hv,hh⟩ := h
  exact ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,hu,hv,
    fun w hw x hx he => imp w x (hh w hw x hx he)⟩

/-- Fulfilling the signed observation property requires only a reduction
of the branch radius made before choosing the length of the interval. -/
theorem HasObservedMarketBranch.signed [hc : letI := δ.1; CompleteSpace Z] [hx : CompleteNormedState σ]
    (tol γ : ℝ) (htol : 0 < tol) (hd : A*ε < d)
    (hr : IsCIRBranchRadius ((@PointwiseBanachAlgebraData.bound Z Ω δ.1 δ.2 D : ℝ) * max K L)
      (H*M) (H*N) r d γ)
    (hi : r ≤ cirIncrementRadius ((@PointwiseBanachAlgebraData.bound Z Ω δ.1 δ.2 D : ℝ) * max K L) tol)
    (hu : HasObservedMarketBranch σ δ η D p a b K L R V M N U H stationary r d m A ε) :
    HasObservedMarketBranchWith σ δ η D p a b K L R V M N U H stationary r d m A ε
      (letI := σ.1
       letI := σ.2
       letI := δ.1
       letI := δ.2
       letI := η.1
       letI := η.2
       fun w => IsObservedSignedState D p a b R V U stationary tol (m w)) := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  let _ : CompleteSpace X := hx
  obtain ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,h,v⟩ := hu
  refine ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,h,v,?_⟩
  intro w hw x hx' he
  have hw' := mem_closedBall_zero_iff.mp hw
  have hd' := ((J.le_opNorm w).trans
    (mul_le_mul hJ hw' (norm_nonneg w) ((norm_nonneg J).trans hJ))).trans hd.le
  have hH := (norm_nonneg T).trans hT
  exact isObservedSignedState_of_fixedPoint D p a b R V U stationary tol P Q S B T
    hP hQ ep eq es eb et (mul_nonneg hH ((norm_nonneg S).trans hS))
    (mul_nonneg hH ((norm_nonneg B).trans hB)) hr hi htol (J w) (m w) x
    (ej w) hd' (mem_closedBall_zero_iff.mp hx') he

end DufetelleMath.MathematicalFinance
