/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field

/-! Upper-exit estimates from uniform stopped first moments. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- The expected stopped factor bounds upper exits by the reciprocal of the localization level. -/
theorem measureReal_upperExit_le_firstMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ≤ᵐ[μ] Y) (hI : Integrable Y μ) {L C : ℝ} (hL : 0 < L)
    (hC : (∫ x, Y x ∂μ) ≤ C) (E : Set Ω) (hExit : ∀ᵐ x ∂μ.restrict E, L ≤ Y x) :
    μ.real E ≤ C / L := by
  apply (le_div_iff₀ hL).mpr
  calc
    μ.real E*L = ∫ _ in E, L ∂μ := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
    _ ≤ ∫ x in E, Y x ∂μ := integral_mono_ae (integrable_const _) hI.integrableOn hExit
    _ ≤ ∫ x, Y x ∂μ := integral_mono_measure Measure.restrict_le_self hY hI
    _ ≤ C := hC

/-- A fixed event that forces arbitrarily large stopped values has measure zero when
all stopped first moments share a finite bound. -/
theorem measure_eq_zero_of_stopped_firstMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : ℕ → Ω → ℝ) (L : ℕ → ℝ) {C : ℝ}
    (hLim : Tendsto L atTop atTop) (hY : ∀ n, 0 ≤ᵐ[μ] Y n)
    (hI : ∀ n, Integrable (Y n) μ) (hC : ∀ n, (∫ x, Y n x ∂μ) ≤ C)
    (E : Set Ω) (hExit : ∀ᶠ n in atTop, ∀ᵐ x ∂μ.restrict E, L n ≤ Y n x) : μ E = 0 := by
  have hB : ∀ᶠ n in atTop, μ.real E ≤ C / L n :=
    ((tendsto_atTop.1 hLim 1).and hExit).mono fun n hn =>
      measureReal_upperExit_le_firstMoment μ (hY n) (hI n) (zero_lt_one.trans_le hn.1) (hC n) E hn.2
  have hZ : Tendsto (fun n => C / L n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hLim).const_mul C
  have hE := le_of_tendsto_of_tendsto tendsto_const_nhds hZ hB
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 (hE.antisymm measureReal_nonneg)

end DufetelleMath.Probability
