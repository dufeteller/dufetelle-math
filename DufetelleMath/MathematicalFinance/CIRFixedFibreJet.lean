/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreJetPair
import DufetelleMath.MathematicalFinance.CIRScalarBochnerJet

/-! Scalar jets times a fixed factor vector, with no energy-state factor. -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : Measure ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i])) 2 τ)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)
local notation "L[" e "," i "]" => (ContinuousLinearMap.toSpanSingleton ℝ e).compLpL 2 (μ[i])

/-- Lift the scalar coordinates along a fixed vector in the factor space. -/
noncomputable def cirFixedFibreJet (e : E) (z : Z) (i : ℤ) (d : ℕ) : V[i] :=
  (L[e,i]).compLpL 2 τ (z i d)

theorem cirFixedFibreJet_ae (e : E) (z : Z) (i : ℤ) (d : ℕ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, cirFixedFibreJet e z i d t x = z i d t x • e := by
  have ha : volume ≪ μ[i] :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight i).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos i x)).ne')
  filter_upwards [(L[e,i]).coeFn_compLpL (z i d)] with t ht
  change cirFixedFibreJet e z i d t = _ at ht
  rw [ht]
  exact ha.ae_eq ((ContinuousLinearMap.toSpanSingleton ℝ e).coeFn_compLpL _)

theorem norm_cirFixedFibreJet_le (e : E) (z : Z) (i : ℤ) (d : ℕ) :
    ‖cirFixedFibreJet e z i d‖ ≤ ‖e‖ * ‖z i d‖ := by
  have h : ‖L[e,i]‖ ≤ ‖e‖ := (ContinuousLinearMap.norm_compLpL_le _).trans_eq
    (ContinuousLinearMap.norm_toSpanSingleton _)
  exact ((L[e,i]).compLpL 2 τ).le_of_opNorm_le
    ((ContinuousLinearMap.norm_compLpL_le _).trans h) _

/-- Scalar weak identities lift to Hilbert observations without an additional
price derivative on the scalar. -/
theorem isCIRFibreJet_fixed {z : Z} {s : ℕ} {B : ℝ} (e : E)
    (hz : ∀ (i : ℤ) (d : ℕ), d ≤ s → ‖z i d‖ ≤ B)
    (he : ∀ i j : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ s, z i d t =ᵐ[volume] z j d t)
    (hw : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d < s, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, z i (d+1) t x*φ x) = -(∫ x, z i d t x*deriv φ x)) :
    IsCIRFibreJet (cirFixedFibreJet e z) s (‖e‖ * B) := by
  constructor
  · intro i d hd
    exact (norm_cirFixedFibreJet_le e z i d).trans (mul_le_mul_of_nonneg_left (hz i d hd) (norm_nonneg _))
  · intro i j d hd
    filter_upwards [cirFixedFibreJet_ae e z i d,cirFixedFibreJet_ae e z j d,he i j] with t ht et he'
    filter_upwards [ht,et,he' d hd] with x hx ex hx'
    exact hx.trans ((congrArg (· • e) hx').trans ex.symm)
  · intro i
    filter_upwards [hw i,ae_all_iff.2 (cirFixedFibreJet_ae e z i)] with t ht et
    intro d hd a φ hφ hf
    have H (k : ℕ) (ψ : ℝ → ℝ) :
        (∫ x, ⟪a,cirFixedFibreJet e z i k t x⟫_ℝ*ψ x) =
          ⟪a,e⟫_ℝ * ∫ x, z i k t x*ψ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [et k] with x hx
      rw [hx,real_inner_smul_right]
      ring
    rw [H,H,ht d hd φ hφ hf,mul_neg]

end DufetelleMath.MathematicalFinance
