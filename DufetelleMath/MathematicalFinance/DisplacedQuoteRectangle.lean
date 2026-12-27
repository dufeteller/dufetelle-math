/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DisplacedPutDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Signs of displaced-market risks and extrema on a full quote rectangle. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem integral_positive_of_positive_mass_subset
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s t : Set Ω} {f : Ω → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s)
    (htPos : 0 < μ t) (hfi : Integrable f μ)
    (hNonneg : ∀ ω ∈ s, 0 ≤ f ω) (hPos : ∀ ω ∈ t, 0 < f ω) :
    0 < ∫ ω in s, f ω ∂μ := by
  have hNonnegAE : 0 ≤ᵐ[μ.restrict s] f :=
    (ae_restrict_mem hs).mono hNonneg
  apply (integral_pos_iff_support_of_nonneg_ae hNonnegAE hfi.integrableOn).mpr
  calc
    0 < μ t := htPos
    _ = μ.restrict s t := by rw [Measure.restrict_apply ht,inter_eq_left.mpr hts]
    _ ≤ μ.restrict s (Function.support f) := measure_mono fun ω hω => (hPos ω hω).ne'

/-- For a centered underlying with positive mass on both sides of the
strike, the displacement derivative of the put is strictly negative. -/
theorem integral_displaced_put_slope_neg
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : Ω → ℝ) (k : ℝ)
    (hU : Measurable U) (hI : Integrable (fun ω => U ω-1) μ)
    (hMean : ∫ ω, (U ω-1) ∂μ = 0)
    (hLow : 0 < μ {ω | U ω < k}) (hHigh : 0 < μ {ω | k < U ω}) :
    (∫ ω in {ω | U ω < k}, (U ω-1) ∂μ) < 0 := by
  let s := {ω | U ω < k}
  let t := {ω | k < U ω}
  have hs : MeasurableSet s := measurableSet_lt hU measurable_const
  have ht : MeasurableSet t := measurableSet_lt measurable_const hU
  rcases le_or_gt k 1 with hk | hk
  · have h := integral_positive_of_positive_mass_subset μ hs hs Subset.rfl hLow hI.neg
      (f := fun ω => -(U ω-1))
      (fun ω (hω : U ω < k) => by linarith only [hω,hk])
      (fun ω (hω : U ω < k) => by linarith only [hω,hk])
    rw [integral_neg] at h
    linarith only [h]
  · have h := integral_positive_of_positive_mass_subset μ hs.compl ht
      (show t ⊆ sᶜ from fun ω (hω : k < U ω) =>
        show ¬ U ω < k from not_lt_of_gt hω)
      hHigh hI
      (fun ω (hω : ¬ U ω < k) => by linarith only [le_of_not_gt hω,hk])
      (fun ω (hω : k < U ω) => by linarith only [hω,hk])
    have he := integral_add_compl hs hI
    rw [hMean] at he
    linarith only [he,h]

/-- Solving the two adjoint equations gives the opposite sensitivities
in the two quoted put prices. -/
theorem displaced_coupon_quote_slope_signs
    {a b c d p l₁ l₂ : ℝ} (hDet : 0 < a*d-b*c)
    (hb : b < 0) (hd : d < 0) (hp : 0 < p)
    (hScale : l₁*a+l₂*c = p) (hShift : l₁*b+l₂*d = 0) :
    l₁ = p*d/(a*d-b*c) ∧ l₂ = -p*b/(a*d-b*c) ∧ l₁ < 0 ∧ 0 < l₂ := by
  have h₁ : l₁ = p*d/(a*d-b*c) := (eq_div_iff hDet.ne').mpr (by
    linear_combination d*hScale-c*hShift)
  have h₂ : l₂ = -p*b/(a*d-b*c) := (eq_div_iff hDet.ne').mpr (by
    linear_combination a*hShift-b*hScale)
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [h₁]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hd) hDet
  · rw [h₂,neg_mul]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hp hb)) hDet

/-- On a covered rectangle the branch derivative signs bound every
compatible coupon price by the prices at the two opposite corners. -/
theorem displaced_coupon_range_of_rectangle (P : ℝ × ℝ → ℝ)
    (DP : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ) {a₁ a₂ b₁ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hP : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, HasFDerivAt P (DP x) x)
    (hLeft : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, DP x (1,0) < 0)
    (hRight : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 < DP x (0,1))
    {x : ℝ × ℝ} (hx : x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂) :
    P (b₁,a₂) ≤ P x ∧ P x ≤ P (a₁,b₂) := by
  have hAnti (y : ℝ) (hy : y ∈ Icc a₂ b₂) : AntitoneOn (fun z => P (z,y)) (Icc a₁ b₁) := by
    have hD (z : ℝ) (hz : z ∈ Icc a₁ b₁) : HasDerivAt (fun z => P (z,y)) (DP (z,y) (1,0)) z :=
      HasFDerivAt.comp_hasDerivAt_of_eq z (hP _ ⟨hz,hy⟩) ((hasDerivAt_id z).prodMk
        (hasDerivAt_const z y)) rfl
    refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
      (fun z hz => ?_)).antitoneOn
    rw [(hD z (interior_subset hz)).deriv]
    exact hLeft _ ⟨interior_subset hz,hy⟩
  have hMono (y : ℝ) (hy : y ∈ Icc a₁ b₁) : MonotoneOn (fun z => P (y,z)) (Icc a₂ b₂) := by
    have hD (z : ℝ) (hz : z ∈ Icc a₂ b₂) : HasDerivAt (fun z => P (y,z)) (DP (y,z) (0,1)) z :=
      HasFDerivAt.comp_hasDerivAt_of_eq z (hP _ ⟨hy,hz⟩) ((hasDerivAt_const z y).prodMk
        (hasDerivAt_id z)) rfl
    refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
      (fun z hz => ?_)).monotoneOn
    rw [(hD z (interior_subset hz)).deriv]
    exact hRight _ ⟨hy,interior_subset hz⟩
  have hA₁ : a₁ ∈ Icc a₁ b₁ := ⟨le_rfl,h₁⟩
  have hA₂ : a₂ ∈ Icc a₂ b₂ := ⟨le_rfl,h₂⟩
  have hB₁ : b₁ ∈ Icc a₁ b₁ := ⟨h₁,le_rfl⟩
  have hB₂ : b₂ ∈ Icc a₂ b₂ := ⟨h₂,le_rfl⟩
  obtain ⟨hx₁,hx₂⟩ := hx
  exact ⟨(hMono b₁ hB₁ hA₂ hx₂ hx₂.1).trans (hAnti x.2 hx₂ hx₁ hB₁ hx₁.2),
    (hAnti x.2 hx₂ hA₁ hx₁ hx₁.1).trans (hMono a₁ hA₁ hx₂ hB₂ hx₂.2)⟩

end DufetelleMath.MathematicalFinance
