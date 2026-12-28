/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Square norms of Bochner sections with specified almost-everywhere representatives. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The square integral of an `L²` representative is the square of its norm. -/
theorem lintegral_enorm_pow_two_eq_lp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (u : Lp E 2 μ) :
    ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ = ‖u‖ₑ ^ (2 : ℝ) := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := u) (p := (2 : ℝ≥0∞)) (by norm_num)
    (by norm_num) (Lp.aestronglyMeasurable u)
  rw [← Lp.enorm_def] at h
  norm_num only [ENNReal.toReal_ofNat] at h
  calc
    _ = (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 / 2 : ℝ) * 2) := by norm_num
    _ = ((∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_mul _ _ _
    _ = _ := congrArg (fun x : ℝ≥0∞ => x ^ (2 : ℝ)) h.symm

/-- The time-space square integral of representatives equals the square of the nested Bochner norm. -/
theorem lintegral_lintegral_enorm_pow_two_eq_lp_sections {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {τ : Measure α} {μ : Measure β} (u : Lp (Lp E 2 μ) 2 τ) (f : α → β → E)
    (hf : ∀ᵐ t ∂τ, f t =ᵐ[μ] u t) :
    ∫⁻ t, (∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂μ) ∂τ = ‖u‖ₑ ^ (2 : ℝ) := by
  calc
    _ = ∫⁻ t, ‖u t‖ₑ ^ (2 : ℝ) ∂τ := by
      apply lintegral_congr_ae
      filter_upwards [hf] with t ht
      exact (lintegral_congr_ae (ht.mono fun x hx => congrArg (fun y : E => ‖y‖ₑ ^ (2 : ℝ)) hx)).trans
        (lintegral_enorm_pow_two_eq_lp (u t))
    _ = _ := lintegral_enorm_pow_two_eq_lp u

/-- The square on a product measure has the nested norm whenever its sections have the stated representatives. -/
theorem lintegral_prod_enorm_pow_two_eq_lp_sections {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {τ : Measure α} {μ : Measure β} [SFinite μ] (u : Lp (Lp E 2 μ) 2 τ) (f : α × β → E)
    (hM : AEMeasurable f (τ.prod μ)) (hf : ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[μ] u t) :
    ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂τ.prod μ = ‖u‖ₑ ^ (2 : ℝ) := by
  let F (z : α × β) := ‖f z‖ₑ ^ (2 : ℝ)
  have hF : AEMeasurable F (τ.prod μ) :=
    (ENNReal.continuous_rpow_const (y := 2)).measurable.comp_aemeasurable hM.enorm
  exact (lintegral_prod F hF).trans (lintegral_lintegral_enorm_pow_two_eq_lp_sections u (fun t x => f (t,x)) hf)

end DufetelleMath.Analysis
