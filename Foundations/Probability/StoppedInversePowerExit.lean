/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Lower-exit estimates from uniform stopped inverse moments. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- An inverse moment controls the probability of a lower exit of
a localized positive factor. The exponent and the moment budget are
unchanged by the passage to the exit event. -/
theorem measureReal_lowerExit_le_inverseMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → ℝ)
    (hY : ∀ᵐ x ∂μ, 0 < Y x)
    {ε p C : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hI : Integrable (fun x => (Y x)^(-p)) μ)
    (hC : (∫ x, (Y x)^(-p) ∂μ) ≤ C)
    (E : Set Ω) (hExit : ∀ᵐ x ∂μ.restrict E, Y x ≤ ε) :
    μ.real E ≤ C*ε^p := by
  let f := fun x => (Y x)^(-p)
  have hExitBound : ∀ᵐ x ∂μ.restrict E, ε^(-p) ≤ f x := by
    filter_upwards [ae_restrict_of_ae hY,hExit] with x hx hxe
    exact Real.rpow_le_rpow_of_nonpos hx hxe (neg_nonpos.mpr hp.le)
  have hf₀ : 0 ≤ᵐ[μ] f := hY.mono fun _ h => Real.rpow_nonneg h.le _
  have hBound : μ.real E*ε^(-p) ≤ C := calc
    _ = ∫ _ in E, ε^(-p) ∂μ := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
    _ ≤ ∫ x in E, f x ∂μ := integral_mono_ae (integrable_const _) hI.integrableOn hExitBound
    _ ≤ ∫ x, f x ∂μ := integral_mono_measure Measure.restrict_le_self hf₀ hI
    _ ≤ _ := hC
  rw [Real.rpow_neg hε.le,← div_eq_mul_inv] at hBound
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hε _)).1 hBound

/-- Uniform stopped inverse moments rule out a lower-boundary event
that forces the stopped values below a deterministic vanishing sequence.
The hypothesis only needs to hold for all sufficiently large stops. -/
theorem measure_eq_zero_of_stopped_inverseMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) {p C : ℝ} (hp : 0 < p)
    (hε : ∀ n, 0 < ε n) (hεLim : Tendsto ε atTop (𝓝 0))
    (hY : ∀ n, ∀ᵐ x ∂μ, 0 < Y n x)
    (hI : ∀ n, Integrable (fun x => (Y n x)^(-p)) μ)
    (hC : ∀ n, (∫ x, (Y n x)^(-p) ∂μ) ≤ C)
    (E : Set Ω)
    (hExit : ∀ᶠ n in atTop, ∀ᵐ x ∂μ.restrict E, Y n x ≤ ε n) :
    μ E = 0 := by
  have hBound : ∀ᶠ n in atTop, μ.real E ≤ C*(ε n)^p := hExit.mono fun n h =>
    measureReal_lowerExit_le_inverseMoment μ (Y n) (hY n) (hε n) hp (hI n) (hC n) E h
  have hLim := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hεLim).const_mul C
  simp only [Real.zero_rpow hp.ne',mul_zero] at hLim
  have hZero : μ.real E ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hLim hBound
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 (hZero.antisymm measureReal_nonneg)

end DufetelleMath.Probability
