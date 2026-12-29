/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSourceCoefficients
import DufetelleMath.MathematicalFinance.CIRMovingMarketInterval

/-! Restriction of all four scalar coefficient jets with no change in their common bound. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r ν rate ξ b T M : ℝ} {hT : 0 ≤ T}
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "ι[" t "]" => cirMovingInitialInclusion t

theorem cirPointwiseCorrelationJet_initial (t : Θ) (τ : Measure ℝ)
    (h : ∀ μ, IsCIRBoundedPriceJet μ (cirPointwiseCorrelationJet hT a) n M) :
    IsCIRBoundedPriceJet τ (cirPointwiseCorrelationJet t.2.1 (a ∘ ι[t])) n M := by
  let c := fun x => (clampTimeInterval t.2.1 x).val
  have hc : Measurable c := (continuous_subtype_val.comp (clampTimeInterval t.2.1).continuous).measurable
  have key (x : ℝ) : clampTimeInterval hT (c x) = ι[t] (clampTimeInterval t.2.1 x) :=
    clampTimeInterval_apply_of_mem hT (ι[t] (clampTimeInterval t.2.1 x)).property
  have eq : cirPointwiseCorrelationJet t.2.1 (a ∘ ι[t]) =
      fun k x => cirPointwiseCorrelationJet hT a k (c x) := by
    funext k x y
    simp only [cirPointwiseCorrelationJet,Function.comp_apply,key]
  rw [eq]
  have h' := h (τ.map c)
  exact ⟨h'.nonneg,fun k hk =>
    (h'.measurable k hk).comp ((hc.comp measurable_fst).prodMk measurable_snd),
    ae_of_ae_map hc.aemeasurable h'.bound, ae_of_ae_map hc.aemeasurable h'.deriv⟩

theorem HasCIRMovingSourceJet.initial
    (h : ∀ μ, HasCIRMovingSourceJet hT μ ν rate ξ b a ρ n M)
    (t : Θ) (τ : Measure ℝ) :
    HasCIRMovingSourceJet t.2.1 τ ν rate ξ b (a ∘ ι[t]) (ρ ∘ ι[t]) n M :=
  ⟨cirPointwiseCorrelationJet_initial t τ (fun μ => (h μ).price),
   cirPointwiseCorrelationJet_initial t τ (fun μ => (h μ).drift),
   cirPointwiseCorrelationJet_initial t τ (fun μ => (h μ).transport),
   cirPointwiseCorrelationJet_initial t τ (fun μ => (h μ).covariance)⟩

end DufetelleMath.MathematicalFinance
