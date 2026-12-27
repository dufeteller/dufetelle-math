/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakScalarUnitIntervalBound
import Foundations.Analysis.BochnerPrimitive

/-! Reconstruct Hilbert-valued price states from scalar weak tests. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem locallyIntegrable_weakPrimitive_pairing (a : H) {f : ℝ → H}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun x => ⟪a,f x⟫_ℝ) volume := by
  intro x
  obtain ⟨s,hs,hi⟩ := hf x
  exact ⟨s,hs,(innerSL ℝ a).integrable_comp hi⟩

/-- Weak scalar tests against every fixed Hilbert direction determine a common
Bochner primitive, including its constant of integration. -/
theorem exists_weakHilbert_pricePrimitive (f g : ℝ → H)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hWeak : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,g x⟫_ℝ*φ x) = -(∫ x, ⟪a,f x⟫_ℝ*deriv φ x)) :
    ∃ c : H, let F := fun x => c+∫ s in 0..x, g s
      f =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
        ∀ᵐ x ∂volume, HasDerivAt F (g x) x := by
  let P (x : ℝ) := ∫ s in 0..x, g s
  have hI (p q : ℝ) : IntervalIntegrable g volume p q :=
    intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hScalar (a : H) : ∃ c : ℝ, ∀ᵐ x ∂volume, ⟪a,f x-P x⟫_ℝ = c := by
    obtain ⟨c,hc,_,_⟩ := LSV.weak_derivative_has_ac_representative
      (fun x => ⟪a,f x⟫_ℝ) (fun x => ⟪a,g x⟫_ℝ)
      (locallyIntegrable_weakPrimitive_pairing a hf) (locallyIntegrable_weakPrimitive_pairing a hg) (hWeak a)
    refine ⟨c,hc.mono fun x hx => ?_⟩
    have hp : (∫ s in 0..x, ⟪a,g s⟫_ℝ) = ⟪a,P x⟫_ℝ :=
      (innerSL ℝ a).intervalIntegral_comp_comm (hI 0 x)
    change ⟪a,f x⟫_ℝ = c+(∫ s in 0..x, ⟪a,g s⟫_ℝ) at hx
    rw [inner_sub_right,hx,hp,add_sub_cancel_right]
  obtain ⟨e,he⟩ := TopologicalSpace.exists_dense_seq H
  choose k hk using fun n => hScalar (e n)
  have hall : ∀ᵐ x ∂volume, ∀ n, ⟪e n,f x-P x⟫_ℝ = k n := ae_all_iff.2 hk
  obtain ⟨y,hy⟩ := hall.exists
  let c := f y-P y
  let F (x : ℝ) := c+P x
  have hRep : f =ᵐ[volume] F := by
    filter_upwards [hall] with x hx
    have hPair (a : H) : ⟪a,f x-P x⟫_ℝ = ⟪a,c⟫_ℝ :=
      he.induction_on a (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
        (fun n => (hx n).trans (hy n).symm)
    have hz : ⟪f x-P x-c,f x-P x-c⟫_ℝ = 0 := by
      rw [inner_sub_right,hPair,sub_self]
    have h := inner_self_eq_zero.mp hz
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  refine ⟨c,hRep,fun a b => ?_,?_⟩
  · have ac := absolutelyContinuousOnInterval_bochnerPrimitive (hI a b) left_mem_uIcc
    have hc : AbsolutelyContinuousOnInterval (fun x => (c+P a)+(∫ s in a..x, g s)) a b := by
      simpa only [AbsolutelyContinuousOnInterval,dist_add_left] using ac
    apply hc.congr
    intro x _
    change c+P a+(∫ s in a..x, g s) = c+P x
    rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a x)]
  · exact (LocallyIntegrable.ae_hasDerivAt_integral hg).mono (fun _ hx => (hx 0).const_add c)

/-- A unit price band controls the supremum of the common Hilbert-valued
representative by the two original square-integrable norms on that band. -/
theorem exists_weakHilbert_unitIntervalBound (f g : ℝ → H)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hWeak : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,g x⟫_ℝ*φ x) = -(∫ x, ⟪a,f x⟫_ℝ*deriv φ x)) :
    ∃ F : ℝ → H, f =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
      (∀ᵐ x ∂volume, HasDerivAt F (g x) x) ∧
      ∀ a : ℝ, MemLp f 2 (volume.restrict (Ioc a (a+1))) → MemLp g 2 (volume.restrict (Ioc a (a+1))) →
        ∀ x ∈ Icc a (a+1), ‖F x‖ ≤ Real.sqrt (∫ t in a..(a+1), ‖f t‖^2)+
          Real.sqrt (∫ t in a..(a+1), ‖g t‖^2) := by
  obtain ⟨c,hRep,hAC,hDeriv⟩ := exists_weakHilbert_pricePrimitive f g hf hg hWeak
  let F (x : ℝ) := c+∫ s in 0..x, g s
  refine ⟨F,hRep,hAC,hDeriv,?_⟩
  intro a hf₂ hg₂ x hx
  have hI (p q : ℝ) : IntervalIntegrable g volume p q :=
    intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hp (t : ℝ) (_ : t ∈ Icc a (a+1)) : F t = F a+∫ s in a..t, g s := by
    change c+(∫ s in 0..t, g s) = c+(∫ s in 0..a, g s)+(∫ s in a..t, g s)
    rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a t)]
  have he : f =ᵐ[volume.restrict (Ioc a (a+1))] F := ae_restrict_of_ae hRep
  have hF := norm_le_L2_of_unit_intervalPrimitive F g a x hx hp (hf₂.ae_eq he) hg₂
  have hEq : (∫ t in a..(a+1), ‖F t‖^2) = ∫ t in a..(a+1), ‖f t‖^2 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1),intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
    exact integral_congr_ae (he.mono fun t ht => congrArg (fun r : H => ‖r‖^2) ht.symm)
  simpa only [hEq] using hF

end DufetelleMath.Analysis
