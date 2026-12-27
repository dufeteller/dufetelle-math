/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.CalibratedFluxes
import LSV.SelectedFiniteDensitySequence

/-! A diagonal choice that retains prescribed eventual estimates and
simultaneously converges for the density and its variance flux. -/

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

/-- Two strong L¹ convergence statements on each row can be diagonalized
on the same indices while retaining all imposed row-tail estimates. -/
theorem exists_L1_diagonal_with_tails
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (p v : ℕ → ℕ → E → ℝ) (P V : ℕ → E → ℝ) (P₀ V₀ : E → ℝ)
    (hp : ∀ i j, Integrable (p i j) μ) (hv : ∀ i j, Integrable (v i j) μ)
    (hP : ∀ i, Integrable (P i) μ) (hV : ∀ i, Integrable (V i) μ)
    (hP₀ : Integrable P₀ μ) (hV₀ : Integrable V₀ μ)
    (hpL : ∀ i, Tendsto (fun j => ∫ w, |p i j w-P i w| ∂μ) atTop (𝓝 0))
    (hvL : ∀ i, Tendsto (fun j => ∫ w, |v i j w-V i w| ∂μ) atTop (𝓝 0))
    (hPL : Tendsto (fun i => ∫ w, |P i w-P₀ w| ∂μ) atTop (𝓝 0))
    (hVL : Tendsto (fun i => ∫ w, |V i w-V₀ w| ∂μ) atTop (𝓝 0))
    (W : ℕ → ℕ → Prop) (hW : ∀ i, ∀ᶠ j in atTop, W i j) :
    ∃ k : ℕ → ℕ, (∀ i, i ≤ k i ∧ W i (k i)) ∧
      Tendsto (fun i => ∫ w, |p i (k i) w-P₀ w| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ w, |v i (k i) w-V₀ w| ∂μ) atTop (𝓝 0) := by
  have hd (i : ℕ) : ∃ j, (i ≤ j ∧ W i j) ∧
      (∫ w, |p i j w-P i w| ∂μ) < diagonalPenalty i ∧
      (∫ w, |v i j w-V i w| ∂μ) < diagonalPenalty i := by
    have hh := ((hpL i).eventually (eventually_lt_nhds (diagonalPenalty_positive i))).and
      ((hvL i).eventually (eventually_lt_nhds (diagonalPenalty_positive i)))
    exact (((eventually_ge_atTop i).and (hW i)).and hh).exists
  choose k hk using hd
  refine ⟨k,fun i => (hk i).1,?_⟩
  have hlim (f : ℕ → ℕ → E → ℝ) (F : ℕ → E → ℝ) (F₀ : E → ℝ)
      (hf : ∀ i j, Integrable (f i j) μ) (hF : ∀ i, Integrable (F i) μ)
      (hF₀ : Integrable F₀ μ)
      (hb : ∀ i, (∫ w, |f i (k i) w-F i w| ∂μ) < diagonalPenalty i)
      (hF₁ : Tendsto (fun i => ∫ w, |F i w-F₀ w| ∂μ) atTop (𝓝 0)) :
      Tendsto (fun i => ∫ w, |f i (k i) w-F₀ w| ∂μ) atTop (𝓝 0) := by
    have hu (i : ℕ) : (∫ w, |f i (k i) w-F₀ w| ∂μ) ≤
        diagonalPenalty i + ∫ w, |F i w-F₀ w| ∂μ := by
      have hA : Integrable (fun w => |f i (k i) w-F i w|) μ := ((hf i (k i)).sub (hF i)).abs
      have hB : Integrable (fun w => |F i w-F₀ w|) μ := ((hF i).sub hF₀).abs
      have hh := integral_mono ((hf i (k i)).sub hF₀).abs (hA.add hB)
        (fun w => abs_sub_le (f i (k i) w) (F i w) (F₀ w))
      have he : (∫ w, |f i (k i) w-F₀ w| ∂μ) ≤
          (∫ w, |f i (k i) w-F i w| ∂μ) + ∫ w, |F i w-F₀ w| ∂μ := by
        simpa only [Pi.sub_apply,Pi.add_apply,integral_add hA hB] using hh
      exact he.trans (add_le_add (hb i).le le_rfl)
    exact squeeze_zero (fun i => integral_nonneg (fun _ => abs_nonneg _)) hu
      (by simpa only [add_zero] using diagonalPenalty_tendsto.add hF₁)
  exact ⟨hlim p P P₀ hp hP hP₀ (fun i => (hk i).2.1) hPL,
    hlim v V V₀ hv hV hV₀ (fun i => (hk i).2.2) hVL⟩

end LSV
