/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2KernelFlow
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Testing a kernel flow on signed pivot densities. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E] {μ : Measure E}

local notation "H" => (Lp ℝ 2 μ)

private theorem integral_of_positivePivot {R : Measure E} (hac : R ≪ μ)
    (u : H) (hu : ∀ᵐ z ∂μ, 0 ≤ u z) (f : E → ℝ) :
    (∫ z, u z * f z ∂R) = ∫ z, f z ∂R.withDensity (fun z => ENNReal.ofReal (u z)) := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (Lp.stronglyMeasurable u).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hac.ae_le ?_)
  filter_upwards [hu] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]

private theorem integral_sub_pivot {R : Measure E} (hac : R ≪ μ)
    (hi : ∀ u : H, Integrable (fun z => u z) R)
    (u v : H) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, (u-v) z * f z ∂R) = (∫ z, u z * f z ∂R) - ∫ z, v z * f z ∂R := by
  have h (w : H) := (hi w).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  rw [← integral_sub (h u) (h v)]
  refine integral_congr_ae (hac.ae_le ?_)
  filter_upwards [Lp.coeFn_sub u v] with z hz
  rw [hz, Pi.sub_apply, sub_mul]

/-- Every bounded measurable test can be pulled back by the Markov kernel
before pairing with a signed initial density. -/
theorem IsL2KernelFlow.integral_signed {Q : ι → Measure E} {F : ι → ι → H →L[ℝ] H}
    {K : ι → ι → Kernel E E} (h : IsL2KernelFlow Q F K)
    (hac : ∀ t, Q t ≪ μ) (hi : ∀ t, ∀ v : H, Integrable (fun z => v z) (Q t))
    (hp : ∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    {s t : ι} (hst : s ≤ t) (v : H) (f : E → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, F s t v z * f z ∂Q t) = ∫ z, v z * (∫ y, f y ∂K s t z) ∂Q s := by
  let _ := h.markov s t
  let g (z : E) := ∫ y, f y ∂K s t z
  have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hgB (z : E) : ‖g z‖ ≤ B := by
    simpa [g] using norm_integral_le_of_norm_le_const (μ := K s t z) (ae_of_all _ hb)
  have he (u : H) (hu : ∀ᵐ z ∂μ, 0 ≤ u z) :
      (∫ z, F s t u z * f z ∂Q t) = ∫ z, u z * g z ∂Q s := by
    let R := (Q s).withDensity (fun z => ENNReal.ofReal (u z))
    let _ : IsFiniteMeasure R := isFiniteMeasure_withDensity_ofReal (hi s u).2
    have hfi : Integrable f (K s t ∘ₘ R) :=
      Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
    rw [integral_of_positivePivot (hac t) _ (hp s t hst u hu),
      integral_of_positivePivot (hac s) _ hu, ← h.transport s t hst u hu]
    rw [Measure.comp_eq_comp_const_apply] at hfi ⊢
    exact Kernel.integral_comp hfi
  let u := Lp.posPart v
  have hu : ∀ᵐ z ∂μ, 0 ≤ u z := (Lp.coeFn_posPart v).mono fun _ hz =>
    (le_max_right _ _).trans_eq hz.symm
  have hw : ∀ᵐ z ∂μ, 0 ≤ (u - v) z := by
    filter_upwards [Lp.coeFn_posPart v,Lp.coeFn_sub u v] with z hz hsub
    rw [hsub,Pi.sub_apply]
    exact sub_nonneg.mpr ((le_max_left _ _).trans_eq hz.symm)
  change (∫ z, F s t v z * f z ∂Q t) = ∫ z, v z * g z ∂Q s
  rw [← sub_sub_cancel u v,map_sub,
    integral_sub_pivot (hac t) (hi t) _ _ hf hb,
    integral_sub_pivot (hac s) (hi s) _ _ hg hgB,he u hu,he _ hw]

end DufetelleMath.MeasureTheory
