/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedJointFluxExpansion
import DufetelleMath.MathematicalFinance.CIRPreconditionedBranch
import DufetelleMath.MathematicalFinance.CIRPhysicalStateSolutionMap

/-! A common-radius analytic branch retaining every moment, source and inverse observation. -/

set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

namespace BanachLSV

variable {X Z Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Z Ω) (p k : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)

local notation "A" => PointwiseBanachAlgebra D
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp p
local notation "Q" => (PointwiseBanachAlgebra.ofBaseCLM D).comp k
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)

/-- A physical divergence acts on a test by the negative flux pairing.
The original solution map T takes the positive pairing as its argument. -/
theorem isCIRSourceFixedPoint_neg_iff (F : Y) (h : A) (x : X) :
    IsCIRSourceFixedPoint D p k S B (-T) F h x ↔
      ∃ v : A × A, IsCIRPositivePair D P Q h x v ∧
        x = T (-(F + S (J (v - cirPriceVariation (P x - Q x))) + B (J v) x)) := by
  unfold IsCIRSourceFixedPoint
  simp only [map_neg,neg_apply]

end BanachLSV

variable {X Z Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)

    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r d : ℝ)

/-- The center defect equals the pure flux at unit multipliers for the stationary
reference and is zero for the compensated reference. The branch uses the negative of
the positive-pairing inverse for all three physical source terms. -/
def HasObservedSourceBranch : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  letI := η.1
  letI := η.2
  ∃ (P Q : X →L[ℝ] Z) (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X),
    ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧ ‖S‖ ≤ M ∧ ‖B‖ ≤ N ∧ ‖T‖ ≤ H ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    (∀ z w, R z w (S (z,w))) ∧ (∀ z w x, V z w x (B (z,w) x)) ∧ (∀ y, U y (T y)) ∧
    HasCIRRelativeMomentExpansion D P Q ∧ HasCIRJointFluxExpansion D P Q S B ∧
    HasCIRSourceBranch D P Q S B (-T) (if stationary then S (D.one,D.one) else 0) r d

theorem hasObservedSourceBranch [hc : letI := δ.1; CompleteSpace Z] [hx : CompleteNormedState σ]
    (ε : ℝ) (hr : IsCIRBranchRadius ((@PointwiseBanachAlgebraData.bound Z Ω δ.1 δ.2 D : ℝ) * max K L) (H*M) (H*N) r d ε)
    (h : HasObservedJointFluxExpansion σ δ η D p a b K L R V M N)
    (hs : HasBoundedStateSolutionMap η σ U H)
    (hf : letI := δ.1; letI := δ.2; letI := η.1; stationary = true → ∀ y, R D.one D.one y → H*‖y‖ ≤ ε) :
    HasObservedSourceBranch σ δ η D p a b K L R V M N U H stationary r d := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  let _ : CompleteSpace X := hx
  obtain ⟨P,Q,S,B,hP,hQ,hS,hB,ep,eq,es,eb,ha,hg⟩ := h
  obtain ⟨T,hT,et⟩ := hs
  refine ⟨P,Q,S,B,T,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,ha,hg,?_⟩
  apply hasCIRSourceBranch D P Q S B (-T) (hP.trans (le_max_left K L)) (hQ.trans (le_max_right K L))
    hS hB (by rw [norm_neg]; exact hT) hr
  split
  · exact hf (by assumption) _ (es _ _)
  · rw [norm_zero,mul_zero]
    exact hr.1.forcing_pos.le

end DufetelleMath.MathematicalFinance
