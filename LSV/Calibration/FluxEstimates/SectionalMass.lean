/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.NonnegativeProductFibreBound

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

-- Do not infer the integrability of f on the product from its fibre integrals.
-- It is only the normalized flux which is globally integrable.
def sectionFlux (q A : X → ℝ) (f : X×Y → ℝ) (z : X×Y) : ℝ :=
    if 0 < q z.1 ∧ 0 < A z.1 then q z.1*(f z/A z.1) else 0

theorem sectional_normalized_fibre (q A : ℝ) (f : Y → ℝ) (hq : 0 ≤ q)
    (h : 0 < q → Integrable f ν ∧ 0 < A ∧ (∫ y, f y ∂ν) = A) :
    Integrable (fun y => if 0 < q ∧ 0 < A then q*(f y/A) else 0) ν ∧
      (∫ y, if 0 < q ∧ 0 < A then q*(f y/A) else 0 ∂ν) = q := by
  by_cases hq' : 0 < q
  · obtain ⟨hi,hA,hm⟩ := h hq'
    simp only [hq', hA, and_self, if_true]
    refine ⟨(hi.div_const A).const_mul q, ?_⟩
    rw [integral_const_mul, integral_div, hm, div_self hA.ne', mul_one]
  · have hqz : q = 0 := le_antisymm (le_of_not_gt hq') hq
    simp [hqz]

theorem sectional_flux_integrable (q A : X → ℝ) (f : X×Y → ℝ)
    (hq : Integrable q μ) (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hfm : AEStronglyMeasurable (sectionFlux q A f) (μ.prod ν))
    (hf0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ f z)
    (hf : ∀ᵐ x ∂μ, 0 < q x → Integrable (fun y=>f (x,y)) ν ∧
      0 < A x ∧ (∫ y, f (x,y) ∂ν) = A x) :
    Integrable (sectionFlux q A f) (μ.prod ν) ∧
    (∀ᵐ x ∂μ, (∫ y, sectionFlux q A f (x,y) ∂ν) = q x) ∧
    (∫ z, sectionFlux q A f z ∂μ.prod ν) = ∫ x,q x ∂μ := by
  have hF0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ sectionFlux q A f z := by
    filter_upwards [hf0] with z hz
    unfold sectionFlux
    split_ifs with h
    · exact mul_nonneg h.1.le (div_nonneg hz h.2.le)
    · exact le_rfl
  have hF : ∀ᵐ x ∂μ, Integrable (fun y=>sectionFlux q A f (x,y)) ν ∧
      (∫ y, sectionFlux q A f (x,y) ∂ν) = q x := by
    filter_upwards [hq0,hf] with x hx hfx
    exact sectional_normalized_fibre ν (q x) (A x) (fun y=>f (x,y)) hx hfx
  have hi := (LSV.integrable_nonnegative_prod_of_fibre_bound μ ν (sectionFlux q A f) q
    hfm hF0 hq (hF.mono (fun _ hx => ⟨hx.1,hx.2.le⟩))).1
  refine ⟨hi,hF.mono (fun _ hx=>hx.2),?_⟩
  rw [integral_prod _ hi]
  exact integral_congr_ae (hF.mono (fun _ hx=>hx.2))

end
end LSV.FluxEstimates
