/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.SelectedDensitySquareBudget
import LSV.StrongExistence.ActualEntropyRoots

/-! The Fourier density itself is square integrable on the active
cylinder. Its uniform square bound is inherited on the selected limit. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- The selected density belongs to (L²), by the already proved finite
Fisher and mass budgets. A subsequence is used only in the general
lower-semicontinuity of the norm in measure. -/
theorem actual_entropy_density_memLp_two (L : S.StrongDensityLimit) : MemLp L.density 2 μ := by
  obtain ⟨C,hC,hb⟩ := S.density_square_uniform_budget
  obtain ⟨hI,_,ht⟩ := S.actual_density_active_rect_L1 L
  have hμ : μ ≤ (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hpn (j : ℕ) := (S.density_active_rect_integrable (L.index j)).aestronglyMeasurable
  have hmem (j : ℕ) : MemLp (S.density (L.index j)) 2 μ :=
    (memLp_two_iff_integrable_sq (hpn j)).2 ((hb (L.index j)).1.mono_measure hμ)
  have hc (j : ℕ) : eLpNorm (S.density (L.index j)) 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
    have h := hmem j
    rw [← ENNReal.ofReal_toReal h.eLpNorm_ne_top,← Lp.norm_toLp _ h]
    apply ENNReal.ofReal_le_ofReal
    have hm := integral_mono_measure hμ (ae_of_all _ (fun _ => sq_nonneg _)) (hb (L.index j)).1
    have hs := hm.trans (hb (L.index j)).2
    rw [← real_L2_norm_sq h] at hs
    nlinarith only [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg (h.toLp _), hs]
  have hconv := tendstoInMeasure_of_integral_abs_sub_tendsto_zero
    _ _ (fun j => S.density_active_rect_integrable (L.index j)) hI ht
  have hnorm := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hc) hconv hpn
  exact lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top

end LSV.ClassicalSelectedFiniteDensitySequence
