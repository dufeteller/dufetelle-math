/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2TransitionPath

/-! Transition laws and finite histories with independent L² reference and probability curves. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.MeasureTheory

set_option quotPrecheck false
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
variable {μ : Measure E} {Q m : ι → Measure E} {K : ι → ι → Kernel E E}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {P : Measure (ι → E)}
local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "Pos[" v "]" => (∀ᵐ z ∂μ, 0 ≤ (v) z)
local notation "D[" t "," v "]" => (Q t).withDensity (fun z => ENNReal.ofReal ((v) z))

/-- The probability marginals may differ from the finite reference
measures at every date, including the first one. -/
theorem IsL2KernelFlow.prescribed (h : IsL2KernelFlow Q F K)
    (u : ι → H) (hu : ∀ s, Pos[u s]) (hm : ∀ s, m s = D[s,u s])
    (hf : ∀ s t, s ≤ t → F s t (u s) = u t) :
    IsConsistentTransitionFamily m K := by
  refine ⟨h.markov,?_,?_⟩
  · intro s t hst
    rw [hm s,h.transport s t hst _ (hu s),hf s t hst,hm t]
  intro s t r hst htr
  have ha : m s ≪ Q s := (hm s).symm ▸ withDensity_absolutelyContinuous _ _
  exact ha.ae_eq (h.compose _ _ _ hst htr)

omit [LinearOrder ι] in
private theorem restrict_positive_pivot (s : ι) (hac : Q s ≪ μ)
    (v : H) (hv : Pos[v]) {B : Set E} (hB : MeasurableSet B) :
    ∃ w : H, Pos[w] ∧ (D[s,v]).restrict B = D[s,w] := by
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

/-- Each finite past has one nonnegative L² representative at the cut
and all of its future marginals are obtained by the same linear flow.
No identification of an initial reference with the initial law is used. -/
theorem IsL2KernelFlow.prescribed_history (h : IsL2KernelFlow Q F K)
    (hac : ∀ t, Q t ≪ μ) (hc : IsConsistentTransitionFamily m K)
    (hm : ∀ t, ∃ v : H, Pos[v] ∧ m t = D[t,v])
    (hp : ∀ s t, s ≤ t → ∀ v : H, Pos[v] → Pos[F s t v])
    (hl : HasTransitionLaw m K P)
    (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) (I : Finset ι) (s : ι)
    (hs : ∀ i ∈ I, i ≤ s) :
    let R := P.restrict {w | ∀ i ∈ I, w i ∈ B i}
    ∃ v : H, Pos[v] ∧ R.map (fun w => w s) = D[s,v] ∧
      ∀ t, s ≤ t → R.map (fun w => w t) = D[t,F s t v] := by
  intro R
  have prior (J : Finset ι) (r : ι) (hr : ∀ i ∈ J, i < r) :
      ∃ v : H, Pos[v] ∧ transitionEvent m K B J r = D[r,v] := by
    induction J using Finset.induction_on_max generalizing r with
    | empty => rw [transitionEvent_empty]; exact hm r
    | insert i J hi ih =>
      have hir := (hr i (Finset.mem_insert_self _ _)).le
      obtain ⟨v,hv,he⟩ := ih i hi
      obtain ⟨w,hw,hw'⟩ := restrict_positive_pivot i (hac i) v hv (hB i)
      rw [transitionEvent_insert _ _ _ hi,he,hw']
      exact ⟨_,hp i r hir w hw,h.transport i r hir w hw⟩
  have hcut : ∃ v : H, Pos[v] ∧ R.map (fun w => w s) = D[s,v] ∧
      ∀ t, s < t → transitionEvent m K B I t = K s t ∘ₘ D[s,v] := by
    by_cases hi : s ∈ I
    · have hJ (i : ι) (h' : i ∈ I.erase s) : i < s :=
        lt_of_le_of_ne (hs _ (Finset.mem_of_mem_erase h')) (Finset.ne_of_mem_erase h')
      obtain ⟨v,hv,he⟩ := prior _ _ hJ
      obtain ⟨w,hw,hw'⟩ := restrict_positive_pivot s (hac s) v hv (hB s)
      have hd := restrict_grid_last P (I.erase s) s B (hB s)
      rw [Finset.insert_erase hi,hl _ s hJ B hB,he,hw'] at hd
      refine ⟨w,hw,hd,?_⟩
      intro t _
      have h' := transitionEvent_insert m K B hJ t
      rw [Finset.insert_erase hi,he,hw'] at h'
      exact h'
    have hI : ∀ i ∈ I, i < s := fun i h' => lt_of_le_of_ne (hs i h') (fun e => hi (e ▸ h'))
    obtain ⟨v,hv,he⟩ := prior _ _ hI
    refine ⟨v,hv,(hl I s hI B hB).trans he,?_⟩
    intro t ht
    rw [← he,hc.event_comp B I hI ht.le]
  obtain ⟨v,hv,he,hf⟩ := hcut
  refine ⟨v,hv,he,?_⟩
  intro t ht
  rw [← h.transport _ _ ht _ hv]
  rcases ht.eq_or_lt with rfl|hlt
  · rw [h.diagonal,Measure.id_comp,he]
  exact (hl I t (fun i hi => (hs i hi).trans_lt hlt) B hB).trans (hf _ hlt)

end DufetelleMath.MeasureTheory
