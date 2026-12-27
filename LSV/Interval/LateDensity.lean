/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.InteriorExistence

/-!
# Restriction to times bounded away from zero

Strong convergence, nonnegativity and the unit mass of the limiting
slices hold for the same extension to the whole plane. The support
property of the curve and the density statement have different time
quantifiers.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ} {δ : ℝ}

namespace Model
variable (d : Model)
abbrev late (δ : ℝ) := (volume : Measure ℝ).restrict (Icc δ d.T)
abbrev slab (δ : ℝ) := (d.late δ).prod (volume : Measure (ℝ × ℝ))

theorem late_le (hδ : 0 ≤ δ) : d.late δ ≤ d.clock :=
  Measure.restrict_mono (Icc_subset_Icc_left hδ) le_rfl

theorem slab_le (hδ : 0 ≤ δ) : d.slab δ ≤ d.ambient :=
  Measure.prod_mono (d.late_le hδ) le_rfl

theorem slab_times (δ : ℝ) : ∀ᵐ z ∂d.slab δ, z.1 ∈ Icc δ d.T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

theorem extended_mass (t : ℝ) :
    (∫ z, d.extended p (t,z)) = ∫ z, slice p t z ∂d.plane := by
  simpa only [mul_one] using d.extended_average p t (fun _ => 1)

end Model

theorem DensityLimit.strong_late (h : DensityLimit P pn p) (hδ : 0 < δ) :
    Integrable (d.extended p) (d.slab δ) ∧
    (∀ n, Integrable (d.extended (pn n)) (d.slab δ)) ∧
    Tendsto (fun n => ∫ z, |d.extended (pn n) z - d.extended p z| ∂d.slab δ)
      atTop (𝓝 0) := by
  have hp := d.extended_integrable h.strong.1
  have hn (n : ℕ) := d.extended_integrable (h.strong.2.1 n)
  have hl := d.slab_le hδ.le
  refine ⟨hp.mono_measure hl,fun n => (hn n).mono_measure hl,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.strong.2.2
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
  intro n
  exact (integral_mono_measure hl (ae_of_all _ fun _ => abs_nonneg _)
    ((hn n).sub hp).abs).trans_eq (d.extended_distance _ _)

theorem InteriorEquation.late_mass (h : InteriorEquation P μ Q p C) (hδ : 0 < δ) :
    ∀ᵐ t ∂d.late δ, (∫ z, d.extended p (t,z)) = 1 := by
  filter_upwards [ae_mono (d.late_le hδ.le) h.density] with t ht
  have hh : (∫ _ : ℝ × ℝ, (1:ℝ) ∂(C t : Measure (ℝ × ℝ))) = 1 := by
    rw [integral_const,probReal_univ,one_smul]
  rw [ht,Model.sliceLaw,integral_withDensity_ofReal _ _
    (Model.slice_measurable h.measurable t).aemeasurable
    (ae_of_all _ fun _ => h.nonnegative _)] at hh
  rw [d.extended_mass]
  simpa only [smul_eq_mul,mul_one] using hh

end
end LSV.Interval
