/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalMomentSections

/-! Local integrabilities for the conditional moment quotient. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace LSV

private theorem multiply_locallyIntegrable_of_ae_compact_bound
    {g f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hbound : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict K, |g x| ≤ C) :
    LocallyIntegrable (fun x => f x * g x) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨C, hC, hbound⟩ := hbound K hK
  have hi := hf.integrableOn_isCompact hK
  apply (hi.const_mul C).mono (hi.aestronglyMeasurable.mul (hg.mono_measure Measure.restrict_le_self))
  filter_upwards [hbound] with x hx
  change ‖f x * g x‖ ≤ ‖C * f x‖
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (mul_comm _ _)

private theorem HasWeakScalarDerivative.ae_bound_on_compact
    {f D : ℝ → ℝ} (hf : HasWeakScalarDerivative f D) (K : Set ℝ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume.restrict K, |f x| ≤ B := by
  obtain ⟨c, he, hAC, _⟩ := hf.has_ac_representative
  let F := fun x => c + ∫ y in 0..x, D y
  obtain ⟨r, hr⟩ := hK.bddAbove_image continuous_abs.continuousOn
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : K ⊆ Icc (-R) R := by
    intro x hx
    exact abs_le.mp ((hr (mem_image_of_mem abs hx)).trans (le_max_left _ _))
  have hFc : ContinuousOn F K := by
    have h := (hAC (-R) R).continuousOn
    rw [uIcc_of_le (by linarith)] at h
    exact h.mono hsub
  obtain ⟨B,hB⟩ := hK.bddAbove_image (continuous_abs.comp_continuousOn hFc)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hK.measurableSet] with x he hx
  change f x = F x at he
  rw [he]
  exact (hB (mem_image_of_mem (fun y => |F y|) hx)).trans (le_max_left _ _)

/-- The locally bounded marginal inverse and the locally bounded weak
numerator give the five estimates required by the weak quotient rule. -/
private theorem weak_quotient_local_integrabilities
    (p P q Q : ℝ → ℝ) (hp : HasWeakScalarDerivative p P) (hq : HasWeakScalarDerivative q Q)
    (hlower : ∀ K : Set ℝ, IsCompact K →
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict K, c ≤ q x) :
    LocallyIntegrable (fun x => (q x)⁻¹) volume ∧
    LocallyIntegrable (fun x => Q x / (q x)^2) volume ∧
    LocallyIntegrable (fun x => p x / q x) volume ∧
    LocallyIntegrable (fun x => P x / q x) volume ∧
    LocallyIntegrable (fun x => p x * Q x / (q x)^2) volume := by
  have hqm := hq.1.aestronglyMeasurable.aemeasurable
  have hiqm : AEStronglyMeasurable (fun x => (q x)⁻¹) volume := hqm.inv.aestronglyMeasurable
  have hqqm : AEStronglyMeasurable (fun x => ((q x)^2)⁻¹) volume :=
    ((hqm.pow_const (2 : ℕ)).inv).aestronglyMeasurable
  have hpm := hp.1.aestronglyMeasurable
  have hInv : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict K, |(q x)⁻¹| ≤ C := by
    intro K hK
    obtain ⟨c, hc, h⟩ := hlower K hK
    refine ⟨c⁻¹, inv_nonneg.mpr hc.le, ?_⟩
    filter_upwards [h] with x hx
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le hx))]
    exact inv_anti₀ hc hx
  have hInv₂ : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict K, |((q x)^2)⁻¹| ≤ C := by
    intro K hK
    obtain ⟨C, hC, h⟩ := hInv K hK
    refine ⟨C^2, sq_nonneg _, ?_⟩
    filter_upwards [h] with x hx
    rw [← inv_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hi : LocallyIntegrable (fun x => (q x)⁻¹) volume := by
    simpa only [one_mul] using multiply_locallyIntegrable_of_ae_compact_bound
      (locallyIntegrable_const (1 : ℝ)) hiqm hInv
  have hQi : LocallyIntegrable (fun x => Q x / (q x)^2) volume := by
    simpa only [div_eq_mul_inv] using multiply_locallyIntegrable_of_ae_compact_bound
      hq.2.1 hqqm hInv₂
  have hPq : LocallyIntegrable (fun x => P x / q x) volume := by
    simpa only [div_eq_mul_inv] using multiply_locallyIntegrable_of_ae_compact_bound
      hp.2.1 hiqm hInv
  have hpq : LocallyIntegrable (fun x => p x / q x) volume := by
    simpa only [div_eq_mul_inv] using multiply_locallyIntegrable_of_ae_compact_bound
      hp.1 hiqm hInv
  have hpQ : LocallyIntegrable (fun x => p x * Q x / (q x)^2) volume := by
    have h := multiply_locallyIntegrable_of_ae_compact_bound hQi hpm hp.ae_bound_on_compact
    simpa only [div_eq_mul_inv, mul_right_comm (Q _) _ (p _), mul_comm (Q _) (p _)] using h
  exact ⟨hi, hQi, hpq, hPq, hpQ⟩

/-- A positive local lower bound for the true marginal supplies the weighted
integrabilities in the weak quotient rule. The numerator only needs its
weak scalar derivative, from which a locally bounded representative follows. -/
theorem scalar_local_weak_quotient_of_local_lower
    (p P q Q : ℝ → ℝ) (hp : HasWeakScalarDerivative p P) (hq : HasWeakScalarDerivative q Q)
    (hnz : ∀ᵐ x ∂volume, q x ≠ 0)
    (hlower : ∀ K : Set ℝ, IsCompact K →
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict K, c ≤ q x) :
    HasWeakScalarDerivative (fun x => p x / q x) (fun x => P x / q x - p x * Q x / (q x)^2) := by
  obtain ⟨hi, hQi, hpq, hPq, hpQ⟩ := weak_quotient_local_integrabilities p P q Q hp hq hlower
  exact scalar_local_weak_quotient p P q Q hp hq hnz hi hQi hpq hPq hpQ

/-- The factor integrals that define the actual moment satisfy the strong
existence chapter's weak identity when the scalar marginal is locally
bounded below. -/
theorem actual_conditional_moment_weak_derivative_of_local_lower
    (p D V Vx : ℝ × ℝ → ℝ) (q S : ℝ → ℝ)
    (hpi : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0)) (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z * p z) volume)
    (hVD : Integrable (fun z => V z * D z) volume)
    (hVxp : Integrable (fun z => Vx z * p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x * S x))
    (hlower : ∀ K : Set ℝ, IsCompact K →
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict K, c ≤ q x) :
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x *
        (actualCenteredMean p D V S x + actualVarianceLogMean p V Vx x)) := by
  have hW := variance_moment_weak_derivative p D V Vx hp hV hVp hVD hVxp
  obtain ⟨hi, hQi, hpq, hPq, hpQ⟩ := weak_quotient_local_integrabilities _ _ _ _ hW hqs hlower
  exact actual_conditional_moment_weak_derivative p D V Vx q S hpi hp0 hV0 hp hV
    hVp hVD hVxp hm hq hqs hi hQi hpq hPq hpQ

end LSV
