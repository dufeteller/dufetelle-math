/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreBandInputs

/-! Uniform Leibniz estimates for compatible Hilbert-valued price jets. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : Measure ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)
local notation "U[" i "]" => (Lp (Lp ℝ 2 (μ[i])) 2 τ : Type)
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "W" => ((Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2))
variable {n s : ℕ} {B C D : ℝ}

/-- Extension by zero of the finite jet used in the Leibniz sum. -/
noncomputable def cirFibreJetSeq (v : ∀ i : ℤ, Fin (n+1) → V[i]) (i : ℤ) (d : ℕ) : V[i] :=
  if hd : d ≤ n then v i ⟨d,Nat.lt_succ_of_le hd⟩ else 0

omit [InnerProductSpace ℝ E] in
theorem cirFibreJetSeq_apply (v : ∀ i : ℤ, Fin (n+1) → V[i]) (i : ℤ) {d : ℕ} (hd : d ≤ n) :
    cirFibreJetSeq v i d = v i ⟨d,Nat.lt_succ_of_le hd⟩ := dite_eq_left hd

/-- A finite compatible weak jet satisfies the full band input criterion. -/
theorem isCIRFibreJet_of_fin (v : ∀ i : ℤ, Fin (n+1) → V[i])
    (h : ∀ (i : ℤ) (d : Fin (n+1)), ‖v i d‖ ≤ C)
    (hc : ∀ (i j : ℤ) (d : Fin (n+1)), ∀ᵐ t ∂τ, v i d t =ᵐ[volume] v j d t)
    (hw : ∀ᵐ t ∂τ, ∀ (i : ℤ) (d : Fin n) (a : E) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,v i d.succ t x⟫_ℝ*φ x) = -(∫ x, ⟪a,v i d.castSucc t x⟫_ℝ*deriv φ x)) :
    IsCIRFibreJet (cirFibreJetSeq v) n C := by
  constructor
  · intro i d hd
    rw [cirFibreJetSeq_apply v i hd]
    exact h i _
  · intro i j d hd
    rw [cirFibreJetSeq_apply v i hd,cirFibreJetSeq_apply v j hd]
    exact hc i j _
  · intro i
    filter_upwards [hw] with t ht
    intro d hd a φ hφ hf
    rw [cirFibreJetSeq_apply v i hd.le,cirFibreJetSeq_apply v i (Nat.succ_le_of_lt hd)]
    exact ht i ⟨d,hd⟩ a φ hφ hf

/-- Uniform light product budget before reconstruction in a smooth center. -/
noncomputable def cirLightFibreProductBound (s : ℕ) (B C D : ℝ) :=
  (2 : ℝ)^(s+1)*max (B*(W*C)) ((K*D)*B)

/-- Uniform heavy product budget before reconstruction in a smooth center. -/
noncomputable def cirHeavyFibreProductBound (s : ℕ) (B C : ℝ) :=
  (2 : ℝ)^s*max (B*(W*C)) (B*(K*(C+C)))

variable [CompleteSpace E] [SeparableSpace E] [SFinite τ]
    (j : ℤ) [SecondCountableTopology (Lp E 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)))]

/-- At the light weight the heavy pivot is used only through the bound D on
the first three fibre coordinates. -/
theorem exists_cirLightFibreProduct {u : ℕ → U[j]} {v : ∀ i : ℤ, ℕ → V[i]}
    (hs : 1 ≤ s) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : HasCIRScalarBandInputs j s u B)
    (hw : ∀ᵐ t ∂τ, ∀ d < s+1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (d+1) t x*φ x) = -(∫ x, u d t x*deriv φ x))
    (hv : IsCIRFibreJet v (s+1) C)
    (ht : ∀ (i : ℤ) (d : ℕ), d ≤ 2 → ∀ᵐ t ∂τ, ‖v i d t‖ ≤ D) :
    ∃ w : ℕ → V[j], IsCIRWeakProductJet j u (v j) (s+1) (cirLightFibreProductBound s B C D) w := by
  have hC := (norm_nonneg _).trans (hv.bound j 0 (Nat.zero_le _))
  exact exists_cirWeakProductJet j u (v j) (s+1)
    (hasCIRProductBands_light j hB (by positivity) (by positivity) hu (hv.squareBands j)
      (hv.lightBands (by omega) hD ht j)) hw (hv.tests j)

/-- At the heavy weight the order-s scalar multiplier uses a square-time
continuous version of the undifferentiated fibre. -/
theorem exists_cirHeavyFibreProduct {u : ℕ → U[j]} {v : ∀ i : ℤ, ℕ → V[i]}
    (hs : 1 ≤ s) (hB : 0 ≤ B) (hu : HasCIRScalarBandInputs j s u B)
    (hw : ∀ᵐ t ∂τ, ∀ d < s+1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (d+1) t x*φ x) = -(∫ x, u d t x*deriv φ x))
    (hv : IsCIRFibreJet v s C) :
    ∃ w : ℕ → V[j], IsCIRWeakProductJet j u (v j) s (cirHeavyFibreProductBound s B C) w := by
  have hC := (norm_nonneg _).trans (hv.bound j 0 (Nat.zero_le _))
  exact exists_cirWeakProductJet j u (v j) s
    (hasCIRProductBands_heavy j hB (by positivity) hu (hv.squareBands j)
      (hv.heavyBands hs j)) (hw.mono fun _ h d hd => h d (by omega)) (hv.tests j)

end DufetelleMath.MathematicalFinance
