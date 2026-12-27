/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceCalculus

/-!
# Weak differentiation under the factor integral

No common exceptional set of prices for all factor sections is needed.
The bounds are required in iterated almost-everywhere form.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

structure PriceBound (ν : Measure ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable f
  majorant : ∃ K : ℝ → ℝ, Integrable K ν ∧
    ∀ᵐ x ∂volume, ∀ᵐ y ∂ν, |f (x,y)| ≤ K y

namespace PriceBound
variable {ν : Measure ℝ} [SFinite ν] {f F : ℝ × ℝ → ℝ}

theorem locally (h : PriceBound ν f) :
    LocallyIntegrable (fun x => ∫ y, f (x,y) ∂ν) volume := by
  obtain ⟨K,hK,hm⟩ := h.majorant
  refine (continuous_const (y := ∫ y, K y ∂ν)).locallyIntegrable.mono
    h.meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hm] with x hx
  exact (norm_integral_le_of_norm_le hK hx).trans (le_abs_self _)

theorem swap (h : PriceBound ν f) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hk : HasCompactSupport φ) :
    (∫ x, (∫ y, f (x,y) ∂ν) * φ x) = ∫ y, ∫ x, f (x,y) * φ x ∂volume ∂ν := by
  obtain ⟨K,hK,hm⟩ := h.majorant
  have hp : Integrable φ volume := hc.integrable_of_hasCompactSupport hk
  have hi : Integrable (Function.uncurry (fun x y => f (x,y) * φ x))
      ((volume : Measure ℝ).prod ν) := by
    refine (integrable_prod_iff
      (h.meas.mul (hc.measurable.comp measurable_fst)).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hm] with x hx
      exact (hK.mono' (h.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        hx).mul_const (φ x)
    · refine (hp.abs.const_mul (∫ y, K y ∂ν)).mono'
        (h.meas.mul (hc.measurable.comp measurable_fst)).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hm] with x hx
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (hK.mul_const _)
      filter_upwards [hx] with y hy
      simp only [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs,abs_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hi

theorem derivative (h : PriceBound ν f) (h' : PriceBound ν F)
    (hd : ∀ᵐ y ∂ν, SectionDerivative univ (fun x => f (x,y)) (fun x => F (x,y))) :
    SectionDerivative univ (fun x => ∫ y, f (x,y) ∂ν) (fun x => ∫ y, F (x,y) ∂ν) := by
  refine (sectionDerivative_univ_iff _ _).mpr ⟨h.locally,h'.locally,?_⟩
  intro φ hs hk
  rw [h'.swap hs.continuous hk,h.swap (hs.continuous_deriv (by simp)) hk.deriv,
    ← integral_neg]
  exact integral_congr_ae (hd.mono fun _ hy =>
    ((sectionDerivative_univ_iff _ _).mp hy).2.2 φ hs hk)

end PriceBound
end
end LSV.Interval
