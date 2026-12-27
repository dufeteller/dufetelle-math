/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointFluxExpansion
import DufetelleMath.MathematicalFinance.CIRScalarPairStateSource

/-! Composition of the observed moments and the two physical source operators. -/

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

/-- The four bounded maps come with all their observations and a joint expansion
of their composition in the native norm of the target. -/
def HasObservedJointFluxExpansion : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  letI := η.1
  letI := η.2
  ∃ (P Q : X →L[ℝ] Z) (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y),
    ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧ ‖S‖ ≤ M ∧ ‖B‖ ≤ N ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    (∀ z w, R z w (S (z,w))) ∧ (∀ z w x, V z w x (B (z,w) x)) ∧
    HasCIRRelativeMomentExpansion D P Q ∧ HasCIRJointFluxExpansion D P Q S B

theorem hasObservedJointFluxExpansion [hc : letI := δ.1; CompleteSpace Z] [Nonempty Ω]
    (ha : HasBoundedLinearMomentTraces σ δ p a K)
    (hb : HasBoundedLinearMomentTraces σ δ p b L)
    (hs : HasBoundedScalarPairSource δ η R M)
    (hu : HasBoundedScalarPairStateSource δ σ η V N) :
    HasObservedJointFluxExpansion σ δ η D p a b K L R V M N := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  obtain ⟨P,hP,ep⟩ := ha
  obtain ⟨Q,hQ,eq⟩ := hb
  obtain ⟨S,hS,es⟩ := hs
  obtain ⟨B,hB,eb⟩ := hu
  have h := hasCIRRelativeMomentExpansion D P Q
  exact ⟨P,Q,S,B,hP,hQ,hS,hB,ep,eq,es,eb,h,hasCIRJointFluxExpansion D P Q S B h⟩

end DufetelleMath.MathematicalFinance
