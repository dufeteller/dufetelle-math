/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.StoppedFirstMomentExit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Boundary limits from compact stopped Lyapunov tests. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- A compact test only needs to agree with the inverse power on the exit
event. A bound on the test expectation then suffices for the lower-exit limit. -/
theorem cirBoundary_no_lower_exit_of_compact_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y F : ℕ → Ω → ℝ) (ε : ℕ → ℝ) {p C : ℝ} (hp : 0 < p)
    (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hPos : ∀ n, 0 ≤ᵐ[μ] F n) (hI : ∀ n, Integrable (F n) μ)
    (hC : ∀ n, (∫ x, F n x ∂μ) ≤ C) (E : Set Ω)
    (hExit : ∀ᶠ n in atTop, ∀ᵐ x ∂μ.restrict E,
      0 < Y n x ∧ Y n x ≤ ε n ∧ F n x = (Y n x)^(-p)) :
    μ E = 0 := by
  have hBound : ∀ᶠ n in atTop, μ.real E ≤ C*(ε n)^p := hExit.mono fun n hn => by
    have hTest : ∀ᵐ x ∂μ.restrict E, (ε n)^(-p) ≤ F n x := hn.mono fun x hx =>
      (Real.rpow_le_rpow_of_nonpos hx.1 hx.2.1 (neg_nonpos.mpr hp.le)).trans_eq hx.2.2.symm
    have h := measureReal_upperExit_le_firstMoment μ (hPos n) (hI n)
      (Real.rpow_pos_of_pos (hε n) _) (hC n) E hTest
    simpa only [Real.rpow_neg (hε n).le,div_inv_eq_mul] using h
  have hConv := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hLim).const_mul C
  simp only [Real.zero_rpow hp.ne',mul_zero] at hConv
  have hZero := le_of_tendsto_of_tendsto tendsto_const_nhds hConv hBound
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp (hZero.antisymm measureReal_nonneg)

/-- For an upper exit, agreement of the compact test with the linear
Lyapunov test is again needed only on the exit event itself. -/
theorem cirBoundary_no_upper_exit_of_compact_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y F : ℕ → Ω → ℝ) (L : ℕ → ℝ) {C : ℝ} (hLim : Tendsto L atTop atTop)
    (hPos : ∀ n, 0 ≤ᵐ[μ] F n) (hI : ∀ n, Integrable (F n) μ)
    (hC : ∀ n, (∫ x, F n x ∂μ) ≤ C) (E : Set Ω)
    (hExit : ∀ᶠ n in atTop, ∀ᵐ x ∂μ.restrict E, L n ≤ Y n x ∧ F n x = 1+Y n x) :
    μ E = 0 :=
  measure_eq_zero_of_stopped_firstMoment μ F L hLim hPos hI hC E <|
    hExit.mono fun _ h => h.mono fun _ hx =>
      (hx.1.trans (le_add_of_nonneg_left zero_le_one)).trans_eq hx.2.symm

end DufetelleMath.MathematicalFinance
