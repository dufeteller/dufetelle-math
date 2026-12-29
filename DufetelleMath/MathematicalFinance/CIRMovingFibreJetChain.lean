/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFibreJet

/-! Weak derivatives, norm and band compatibility after a time-dependent lift to the factor fibre. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "π₀" => projIcc 0 T hT
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i])) 2 τ)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)

theorem isCIRFibreJet_moving {z : Z} {s : ℕ} {B : ℝ} (e : C(Θ,E))
    (hz : ∀ (i : ℤ) (d : ℕ), d ≤ s → ‖z i d‖ ≤ B)
    (he : ∀ i j : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ s, z i d t =ᵐ[volume] z j d t)
    (hw : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d < s, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, z i (d+1) t x*φ x) = -(∫ x, z i d t x*deriv φ x)) :
    IsCIRFibreJet (cirMovingFibreJet hT e z) s (‖e‖ * B) := by
  constructor
  · intro i d hd
    exact (norm_cirMovingFibreJet_le hT e z i d).trans (mul_le_mul_of_nonneg_left (hz i d hd) (norm_nonneg _))
  · intro i j d hd
    filter_upwards [cirMovingFibreJet_ae hT e z i d,cirMovingFibreJet_ae hT e z j d,he i j] with t ht et he'
    filter_upwards [ht,et,he' d hd] with x hx ex hx'
    exact hx.trans ((congrArg (· • e (π₀ t)) hx').trans ex.symm)
  · intro i
    filter_upwards [hw i,ae_all_iff.2 (cirMovingFibreJet_ae hT e z i)] with t ht et
    intro d hd a φ hφ hf
    have H (k : ℕ) (ψ : ℝ → ℝ) :
        (∫ x, ⟪a,cirMovingFibreJet hT e z i k t x⟫_ℝ*ψ x) =
          ⟪a,e (π₀ t)⟫_ℝ * ∫ x, z i k t x*ψ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [et k] with x hx
      rw [hx,real_inner_smul_right]
      ring
    rw [H,H,ht d hd φ hφ hf,mul_neg]

end DufetelleMath.MathematicalFinance
