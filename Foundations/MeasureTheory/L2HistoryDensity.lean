/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2TransitionPath

/-! Initial data after finitely many events and their exact L² propagation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]

variable {μ : Measure E} {Q : ι → Measure E} {K : ι → ι → Kernel E E}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {a : ι} {P : Measure (ι → E)}

private theorem positiveL2_restrict {R : Measure E} (hac : R ≪ μ)
    (v : Lp ℝ 2 μ) (hv : ∀ᵐ z ∂μ, 0 ≤ v z) {B : Set E} (hB : MeasurableSet B) :
    ∃ w : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ w z) ∧
      (R.withDensity (fun z => ENNReal.ofReal (v z))).restrict B =
        R.withDensity (fun z => ENNReal.ofReal (w z)) := by
  have hi := (Lp.memLp v).indicator hB
  refine ⟨hi.toLp _,?_,?_⟩
  · filter_upwards [hi.coeFn_toLp,hv] with z hz h
    rw [hz]
    by_cases h' : z ∈ B <;> simp [h',h]
  rw [restrict_withDensity hB,← withDensity_indicator hB]
  apply withDensity_congr_ae
  filter_upwards [hac.ae_eq hi.coeFn_toLp] with z hz
  rw [hz]
  by_cases h' : z ∈ B <;> simp [h']

variable [IsFiniteMeasure μ]

private theorem IsL2KernelFlow.event_density (h : IsL2KernelFlow Q F K)
    (ha : ∀ t, a ≤ t) (hac : ∀ t, Q t ≪ μ)
    (hp : ∀ s t, s ≤ t → ∀ v : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) (I : Finset ι) (s : ι)
    (hs : ∀ i ∈ I, i < s) :
    ∃ v : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ v z) ∧
      transitionEvent (fun t => K a t ∘ₘ Q a) K B I s =
        (Q s).withDensity (fun z => ENNReal.ofReal (v z)) := by
  induction I using Finset.induction_on_max generalizing s with
  | empty =>
    have hu := density_indicator_event (hac a) MeasurableSet.univ
    have he := h.transport a s (ha s) _ hu.1
    rw [hu.2,Measure.restrict_univ] at he
    rw [transitionEvent_empty]
    exact ⟨_,hp a s (ha s) _ hu.1,he⟩
  | insert r I hr ih =>
    have hrs := (hs r (Finset.mem_insert_self _ _)).le
    obtain ⟨u,hu,he⟩ := ih r hr
    obtain ⟨w,hw,hw'⟩ := positiveL2_restrict (hac r) u hu (hB r)
    rw [transitionEvent_insert _ _ _ hr,he,hw']
    exact ⟨_,hp r s hrs w hw,h.transport r s hrs w hw⟩

/-- After any finite history up to and including the starting date, one
nonnegative density in the pivot gives every future law by direct propagation. -/
theorem IsL2KernelFlow.history_density (h : IsL2KernelFlow Q F K)
    (ha : ∀ t, a ≤ t) (hac : ∀ t, Q t ≪ μ)
    (hp : ∀ s t, s ≤ t → ∀ v : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    (hl : HasTransitionLaw (fun t => K a t ∘ₘ Q a) K P)
    (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) (I : Finset ι) (s : ι)
    (hs : ∀ i ∈ I, i ≤ s) :
    let R := P.restrict {ω | ∀ i ∈ I, ω i ∈ B i}
    ∃ v : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ v z) ∧
      R.map (fun ω => ω s) = (Q s).withDensity (fun z => ENNReal.ofReal (v z)) ∧
      ∀ t, s ≤ t → R.map (fun ω => ω t) =
        (Q t).withDensity (fun z => ENNReal.ofReal (F s t v z)) := by
  intro R
  have hlI (i : ι) (hi : i ∈ I.erase s) : i < s :=
    lt_of_le_of_ne (hs _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
  obtain ⟨v,hv,he⟩ := h.event_density ha hac hp B hB (I.erase s) s hlI
  have he' : ∃ w : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ w z) ∧
      R.map (fun ω => ω s) = (Q s).withDensity (fun z => ENNReal.ofReal (w z)) ∧
      ∀ t, s ≤ t → R.map (fun ω => ω t) = K s t ∘ₘ R.map (fun ω => ω s) := by
    have hd := (hl _ s hlI B hB).trans he
    by_cases hmem : s ∈ I
    · obtain ⟨w,hw,hw'⟩ := positiveL2_restrict (hac s) v hv (hB s)
      have hr := restrict_grid_last P (I.erase s) s B (hB s)
      rw [Finset.insert_erase hmem,hd,hw'] at hr
      refine ⟨w,hw,hr,fun t hst => ?_⟩
      rcases hst.eq_or_lt with rfl|hlt
      · rw [h.diagonal,Measure.id_comp]
      rw [hr]
      have ht := hl I t (fun i hi => (hs i hi).trans_lt hlt) B hB
      have heq := transitionEvent_insert (fun t => K a t ∘ₘ Q a) K B hlI t
      rw [Finset.insert_erase hmem,he,hw'] at heq
      exact ht.trans heq
    rw [Finset.erase_eq_of_notMem hmem] at hd
    refine ⟨v,hv,hd,fun t hst => ?_⟩
    have hlt : ∀ i ∈ I, i < s := fun i hi => lt_of_le_of_ne (hs i hi) (fun e => hmem (e ▸ hi))
    unfold R
    rw [hl I t (fun i hi => (hlt i hi).trans_le hst) B hB,hl I s hlt B hB,
      (h.consistent ha).event_comp B I hlt hst]
  obtain ⟨w,hw,heq,ht⟩ := he'
  refine ⟨w,hw,heq,fun t hst => ?_⟩
  rw [ht t hst,heq,h.transport s t hst w hw]

end DufetelleMath.MeasureTheory
