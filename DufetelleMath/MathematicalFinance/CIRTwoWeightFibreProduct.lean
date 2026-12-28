/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakProductMap
import DufetelleMath.MathematicalFinance.CIRFibreJetProduct

/-! Simultaneous construction of the two product jets in smooth price weights. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {τ : Measure ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "V[" H "," i "]" => (Lp (Lp H 2 (μ[i])) 2 τ : Type _)
local notation "J[" H "]" => (∀ i : ℤ, ℕ → V[H,i])

/-- The order s scalar input has compatible values, the weak price identities
through order s+1, and all three band bounds needed for Leibniz's rule. -/
structure IsCIRScalarProductInput (u : J[ℝ]) (s : ℕ) (B : ℝ) : Prop where
  bands : ∀ i : ℤ, HasCIRScalarBandInputs i s (u i) B
  centers : ∀ i j : ℤ, ∀ᵐ t ∂τ, u i 0 t =ᵐ[volume] u j 0 t
  tests : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d < s+1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u i (d+1) t x*φ x) = -(∫ x, u i d t x*deriv φ x)

/-- A family of weak product jets with a common bound in all smooth weights,
representing the same price functions on their common domain. -/
structure IsCIRUniformProductJet (u : J[ℝ]) (v : J[E]) (n : ℕ) (B : ℝ) (w : J[E]) : Prop where
  localJet : ∀ i : ℤ, IsCIRWeakProductJet i (u i) (v i) n B (w i)
  centers : ∀ᵐ t ∂τ, ∀ i j : ℤ, ∀ d ≤ n, w i d t =ᵐ[volume] w j d t

/-- All light and heavy products together with compatibility after restriction
of the factor weight by L. The light jet has one additional price derivative. -/
def HasCIRTwoWeightFibreProduct (u : J[ℝ]) (v : J[E]) (v' : J[F]) (L : F →L[ℝ] E)
    (s : ℕ) (B₀ B₁ : ℝ) : Prop :=
  ∃ (w : J[E]) (w' : J[F]), IsCIRUniformProductJet u v (s+1) B₀ w ∧
    IsCIRUniformProductJet u v' s B₁ w' ∧
    ∀ᵐ t ∂τ, ∀ i j : ℤ, ∀ d ≤ s, (L ∘ w' i d t) =ᵐ[volume] w j d t

variable [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F]
    {s n : ℕ} {B C C' D : ℝ}

private theorem uniformProduct_of_local {u : J[ℝ]} {v : J[E]} {A : ℝ}
    (hu : IsCIRScalarProductInput u s B) (hv : IsCIRFibreJet v n C)
    (h : ∀ i : ℤ, ∃ w, IsCIRWeakProductJet i (u i) (v i) n A w) :
    ∃ w, IsCIRUniformProductJet u v n A w := by
  choose w hw using h
  exact ⟨w,hw,ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    (hw i).center_ae (hw j) (hu.centers i j) (hv.centers i j 0 (Nat.zero_le _))⟩

variable [SFinite τ]
    [∀ i : ℤ, SecondCountableTopology (Lp E 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)))]
    [∀ i : ℤ, SecondCountableTopology (Lp F 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)))]

/-- Construction on both weights. The only required equality between the
input fibres is the undifferentiated equality at a common price center. -/
theorem hasCIRTwoWeightFibreProduct_of_jets {u : J[ℝ]} {v : J[E]} {v' : J[F]}
    (L : F →L[ℝ] E) (hs : 1 ≤ s) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : IsCIRScalarProductInput u s B) (hv : IsCIRFibreJet v (s+1) C)
    (hv' : IsCIRFibreJet v' s C')
    (ht : ∀ (i : ℤ) (d : ℕ), d ≤ 2 → ∀ᵐ t ∂τ, ‖v i d t‖ ≤ D)
    (he : ∀ i : ℤ, ∀ᵐ t ∂τ, (L ∘ v' i 0 t) =ᵐ[volume] v i 0 t) :
    HasCIRTwoWeightFibreProduct u v v' L s (cirLightFibreProductBound s B C D)
      (cirHeavyFibreProductBound s B C') := by
  obtain ⟨w,hw⟩ := uniformProduct_of_local hu hv (fun i =>
    exists_cirLightFibreProduct i hs hB hD (hu.bands i) (hu.tests i) hv ht)
  obtain ⟨w',hw'⟩ := uniformProduct_of_local hu hv' (fun i =>
    exists_cirHeavyFibreProduct i hs hB (hu.bands i) (hu.tests i) hv')
  refine ⟨w,w',hw,hw',ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_⟩
  apply (hw'.localJet i).map_ae (hw.localJet j) L (Nat.le_succ s) (hu.centers i j)
  filter_upwards [he i,hv.centers i j 0 (Nat.zero_le _)] with t h₁ h₂
  exact h₁.trans h₂

end DufetelleMath.MathematicalFinance
