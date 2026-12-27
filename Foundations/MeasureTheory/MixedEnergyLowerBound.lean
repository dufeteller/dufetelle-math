/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace LSV
noncomputable section

/-- A reusable double-Fatou theorem for sectional energies. The inner
sequence is already expressed as nonnegative extended values (e.g. |G|^s).
No reflexivity of a Bochner space is required for this step. -/
theorem mixed_energy_lower_bound {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (ν : Measure T) (μ : Measure X) (a : ℕ → T → X → ℝ≥0∞)
    (b : T → X → ℝ≥0∞) (r : ℝ) (hr : 0 < r)
    (ha : ∀ n t, Measurable (a n t))
    (houter : ∀ n, Measurable (fun t => (∫⁻ x, a n t x ∂μ)^r))
    (hpoint : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Tendsto (fun n => a n t x) atTop (𝓝 (b t x)))
    (C : ℝ≥0∞) (hbudget : ∀ n, (∫⁻ t, (∫⁻ x, a n t x ∂μ)^r ∂ν) ≤ C) :
    (∫⁻ t, (∫⁻ x, b t x ∂μ)^r ∂ν) ≤ C := by
  have hinner : ∀ᵐ t ∂ν, (∫⁻ x, b t x ∂μ) ≤ liminf (fun n => ∫⁻ x, a n t x ∂μ) atTop := by
    filter_upwards [hpoint] with t ht
    calc
      (∫⁻ x, b t x ∂μ) = ∫⁻ x, liminf (fun n => a n t x) atTop ∂μ :=
        lintegral_congr_ae (ht.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le (fun n => ha n t)
  have hpow : ∀ᵐ t ∂ν, (∫⁻ x, b t x ∂μ)^r ≤
      liminf (fun n => (∫⁻ x, a n t x ∂μ)^r) atTop := by
    filter_upwards [hinner] with t ht
    calc
      _ ≤ (liminf (fun n => ∫⁻ x, a n t x ∂μ) atTop)^r := ENNReal.rpow_le_rpow ht hr.le
      _ = _ := by
        change ENNReal.orderIsoRpow r hr (liminf (fun n => ∫⁻ x, a n t x ∂μ) atTop) =
          liminf (fun n => ENNReal.orderIsoRpow r hr (∫⁻ x, a n t x ∂μ)) atTop
        refine OrderIso.liminf_apply (ENNReal.orderIsoRpow r hr) ?_ ?_ ?_ ?_ <;> isBoundedDefault
  calc
    _ ≤ ∫⁻ t, liminf (fun n => (∫⁻ x, a n t x ∂μ)^r) atTop ∂ν := lintegral_mono_ae hpow
    _ ≤ liminf (fun n => ∫⁻ t, (∫⁻ x, a n t x ∂μ)^r ∂ν) atTop := lintegral_liminf_le houter
    _ ≤ C := liminf_le_of_frequently_le' (.of_forall hbudget)

end
end LSV
