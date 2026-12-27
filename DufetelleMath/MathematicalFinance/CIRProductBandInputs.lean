/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakProductJet
import Foundations.Analysis.MixedPriceJetFluxRepresentatives
import DufetelleMath.MathematicalFinance.CIRWeightedBandMixedProducts

/-! Reconstruction bounds from the precise scalar and fibre orders used by Leibniz's rule. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : Measure ℝ}
    (j : ℤ)
local notation "I[" i "]" => Icc (i : ℝ) ((i : ℝ)+1)
local notation "ν[" i "]" => volume.comap (Subtype.val : I[i] → ℝ)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "U" => (Lp (Lp ℝ 2 μ) 2 τ : Type)
local notation "V" => (Lp (Lp E 2 μ) 2 τ : Type _)
local notation "Y[" i "]" => (Lp (Lp E 2 (ν[i])) 2 τ : Type _)

attribute [local instance] isFiniteMeasure_cirUnitPriceBand

/-- Scalar band data at a fixed smooth reference center. The continuous multiplier
is only requested below s and the top derivative is measured in square time. -/
def HasCIRScalarBandInputs (s : ℕ) (u : ℕ → U) (B : ℝ) : Prop :=
  ∀ i : ℤ, ∃ (b : ℕ → Lp C(I[i],ℝ) ⊤ τ) (b₂ : ℕ → Lp (Lp ℝ 2 (ν[i])) 2 τ)
      (bTop : Lp (Lp ℝ 2 (ν[i])) ⊤ τ),
    (∀ d < s, ‖b d‖ ≤ B) ∧ (∀ d ≤ s+1, ‖b₂ d‖ ≤ B) ∧ ‖bTop‖ ≤ B ∧
    (∀ d < s, ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], b d t x = u d t x) ∧
    (∀ d ≤ s+1, ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], b₂ d t x = u d t x) ∧
    (∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], bTop t x = u s t x)

/-- The square-time fibre coordinates in the ordinary band norm. -/
def HasCIRSquareBandInputs (n : ℕ) (v : ℕ → V) (B : ℝ) : Prop :=
  ∀ i : ℤ, ∃ r : ℕ → Y[i], (∀ d ≤ n, ‖r d‖ ≤ B) ∧
    ∀ d ≤ n, ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], r d t x = v d t x

/-- The two low light coordinates have strong representatives from the heavy pivot. -/
def HasCIRLightBandInputs (v : ℕ → V) (B : ℝ) : Prop :=
  ∀ i : ℤ, ∃ r : ℕ → Lp C(I[i],E) ⊤ τ, (∀ d ≤ 1, ‖r d‖ ≤ B) ∧
    ∀ d ≤ 1, ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], r d t x = v d t x

/-- The undifferentiated heavy fibre has a continuous price version in square time. -/
def HasCIRHeavyBandInputs (v : ℕ → V) (B : ℝ) : Prop :=
  ∀ i : ℤ, ∃ r : Lp C(I[i],E) 2 τ, ‖r‖ ≤ B ∧
    ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], r t x = v 0 t x

variable {s : ℕ} {B C D : ℝ}

/-- The two highest scalar derivatives use only the first two strong fibre coordinates. -/
theorem hasCIRProductBands_light {u : ℕ → U} {v : ℕ → V} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : HasCIRScalarBandInputs j s u B) (hv : HasCIRSquareBandInputs j (s+1) v C)
    (ht : HasCIRLightBandInputs j v D) (k : ℕ) (hk : k ≤ s+1) :
    HasCIRProductBands j u v k ((2 : ℝ)^(s+1)*max (B*C) (D*B)) := by
  intro i
  obtain ⟨b,b₂,_,nb,nb₂,_,eb,eb₂,_⟩ := hu i
  obtain ⟨r,nr,er⟩ := hv i
  obtain ⟨q,nq,eq⟩ := ht i
  refine ⟨lightMixedPriceFluxJet s k b r b₂ q,?_,?_⟩
  · have H := norm_lightMixedPriceFluxJet_le hk b r b₂ q hB hD
      (fun d _ hd => nb d hd) (fun d hd => nr d (hd.trans hk))
      (fun d hd _ => nb₂ d (hd.trans hk)) nq
    exact H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
      (le_max_of_le_left (mul_nonneg hB hC)))
  · have H := ae_ae_lightMixedPriceFluxJet_of_range s k b r b₂ q
      (fun d t x => u d t x) (fun d t x => v d t x) eb
      (fun d hd => er d (hd.trans hk)) (fun d hd _ => eb₂ d (hd.trans hk))
      (fun d hd => eq d (by omega))
    exact H.mono fun _ he => EventuallyEq.symm he

/-- At the heavy level only the order-s scalar term requires a continuous fibre. -/
theorem hasCIRProductBands_heavy {u : ℕ → U} {v : ℕ → V} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : HasCIRScalarBandInputs j s u B) (hv : HasCIRSquareBandInputs j s v C)
    (ht : HasCIRHeavyBandInputs j v D) (k : ℕ) (hk : k ≤ s) :
    HasCIRProductBands j u v k ((2 : ℝ)^s*max (B*C) (B*D)) := by
  intro i
  obtain ⟨b,_,bTop,nb,_,nt,eb,_,et⟩ := hu i
  obtain ⟨r,nr,er⟩ := hv i
  obtain ⟨q,nq,eq⟩ := ht i
  refine ⟨heavyMixedPriceFluxJet s k b r bTop q,?_,?_⟩
  · have H := norm_heavyMixedPriceFluxJet_le hk b r bTop q hB
      (fun d _ hd => nb d hd) (fun d hd => nr d (hd.trans hk))
    exact H.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
      (max_le_max le_rfl (mul_le_mul nt nq (norm_nonneg q) hB))
      (le_max_of_le_left (mul_nonneg hB hC)) (by positivity))
  · have H := ae_ae_heavyMixedPriceFluxJet_of_range hk b r bTop q
      (fun d t x => u d t x) (fun d t x => v d t x) eb
      (fun d hd => er d (hd.trans hk)) et eq
    exact H.mono fun _ he => EventuallyEq.symm he

end DufetelleMath.MathematicalFinance
