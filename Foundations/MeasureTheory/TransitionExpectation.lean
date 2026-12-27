/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.TransitionPathLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Expectations given a bounded measurable test of finitely many past coordinates. -/

open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
variable {Q : ι → Measure E} {K : ι → ι → Kernel E E} {P : Measure (ι → E)}

private theorem HasTransitionLaw.history_event
    (hc : IsConsistentTransitionFamily Q K) (h : HasTransitionLaw Q K P)
    (hd : ∀ t, K t t = Kernel.id) {s t : ι} (hst : s ≤ t)
    (I : Finset ι) (hI : ∀ i ∈ I, i ≤ s)
    (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    let R := P.restrict {ω | ∀ i ∈ I, ω i ∈ B i}
    R.map (fun ω => ω t) = K s t ∘ₘ R.map (fun ω => ω s) := by
  dsimp only
  rcases hst.eq_or_lt with rfl | hlt
  · rw [hd, Measure.id_comp]
  rw [h I t (fun i hi => (hI i hi).trans_lt hlt) B hB]
  by_cases hs : s ∈ I
  · have hl (i : ι) (hi : i ∈ I.erase s) : i < s :=
      lt_of_le_of_ne (hI _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    have hr := restrict_grid_last P (I.erase s) s B (hB s)
    rw [Finset.insert_erase hs, h _ s hl B hB] at hr
    have he := transitionEvent_insert Q K B hl t
    rw [Finset.insert_erase hs] at he
    rw [hr, he]
  have hl (i : ι) (hi : i ∈ I) : i < s :=
    lt_of_le_of_ne (hI i hi) (fun e => hs (e ▸ hi))
  rw [h I s hl B hB, hc.event_comp B I hl hlt.le]

variable [IsProbabilityMeasure P]

/-- Joint law of a finite history and a later coordinate, obtained by drawing
the later state from the transition applied at the intermediate time. -/
theorem HasTransitionLaw.history_joint
    (hc : IsConsistentTransitionFamily Q K) (h : HasTransitionLaw Q K P)
    (hd : ∀ t, K t t = Kernel.id) {s t : ι} (hst : s ≤ t)
    (I : Finset ι) (hI : ∀ i ∈ I, i ≤ s) :
    let r := I.restrict (π := fun _ => E)
    let L := (K s t).comap (fun ω : ι → E => ω s) (measurable_pi_apply s)
    P.map (fun ω => (r ω, ω t)) =
      (P ⊗ₘ L).map (fun p => (r p.1, p.2)) := by
  intro r L
  have hk := hc.markov s t
  have hl : IsMarkovKernel L := by unfold L; infer_instance
  have hr : Measurable r := Finset.measurable_restrict I
  have hm : Measurable (fun ω : ι → E => (r ω, ω t)) :=
    hr.prodMk (measurable_pi_apply t)
  have hn : Measurable (fun p : (ι → E) × E => (r p.1, p.2)) :=
    (hr.comp measurable_fst).prodMk measurable_snd
  refine ext_of_generate_finite _
    (generateFrom_eq_prod (generateFrom_pi (α := fun _ : I => E))
      MeasurableSpace.generateFrom_measurableSet
      (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)
      isCountablySpanning_measurableSet).symm
    (isPiSystem_pi.prod MeasurableSpace.isPiSystem_measurableSet) ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨_, ⟨S, hS, rfl⟩, D, hD, rfl⟩
  change MeasurableSet D at hD
  have hs : MeasurableSet (univ.pi S) := MeasurableSet.pi countable_univ hS
  let B (i : ι) := if hi : i ∈ I then S ⟨i,hi⟩ else univ
  have hb (i : ι) : MeasurableSet (B i) := by
    unfold B
    split
    · exact hS _ (mem_univ _)
    · exact MeasurableSet.univ
  let A := {ω : ι → E | ∀ i ∈ I, ω i ∈ B i}
  have he : r ⁻¹' univ.pi S = A := by
    ext ω
    rw [mem_preimage, mem_univ_pi]
    constructor
    · intro hω i hi
      rw [show B i = S ⟨i,hi⟩ from dite_eq_left hi]
      exact hω ⟨i,hi⟩
    · intro hω i
      have hi := hω i i.prop
      rw [show B i = S i from dite_eq_left i.prop] at hi
      exact hi
  have hA : MeasurableSet A := he ▸ hr hs
  rw [Measure.map_apply hm (hs.prod hD), Measure.map_apply hn (hs.prod hD)]
  change P ((r ⁻¹' univ.pi S) ∩ ((fun ω : ι → E => ω t) ⁻¹' D)) =
    (P ⊗ₘ L) ((r ⁻¹' univ.pi S) ×ˢ D)
  rw [he, inter_comm, ← Measure.restrict_apply ((measurable_pi_apply t) hD),
    ← Measure.map_apply (measurable_pi_apply t) hD,
    Measure.compProd_apply_prod hA hD]
  have hev : (P.restrict A).map (fun ω => ω t) =
      K s t ∘ₘ (P.restrict A).map (fun ω => ω s) :=
    h.history_event hc hd hst I hI B hb
  rw [hev, Measure.bind_apply hD (K s t).aemeasurable,
    lintegral_map ((K s t).measurable_coe hD) (measurable_pi_apply s)]
  rfl

/-- Bounded measurable histories up to and including time s can be paired
with a terminal payoff by propagating just that payoff from s to t. -/
theorem HasTransitionLaw.history_integral
    (hc : IsConsistentTransitionFamily Q K) (h : HasTransitionLaw Q K P)
    (hd : ∀ t, K t t = Kernel.id) {s t : ι} (hst : s ≤ t)
    (I : Finset ι) (hI : ∀ i ∈ I, i ≤ s)
    (g : (I → E) → ℝ) (hg : Measurable g) {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M)
    (f : E → ℝ) (hf : Measurable f) {B : ℝ} (hb' : ∀ z, ‖f z‖ ≤ B) :
    (∫ ω, g (I.restrict (π := fun _ => E) ω) * f (ω t) ∂P) =
      ∫ ω, g (I.restrict (π := fun _ => E) ω) * (∫ y, f y ∂K s t (ω s)) ∂P := by
  let r := I.restrict (π := fun _ => E)
  let L := (K s t).comap (fun ω : ι → E => ω s) (measurable_pi_apply s)
  have hk := hc.markov s t
  have hl : IsMarkovKernel L := by unfold L; infer_instance
  have hr : Measurable r := Finset.measurable_restrict I
  let F (ω : ι → E) := (r ω, ω t)
  let G (p : (ι → E) × E) := (r p.1, p.2)
  let u (q : (I → E) × E) := g q.1 * f q.2
  have hm : Measurable F := hr.prodMk (measurable_pi_apply t)
  have hn : Measurable G := (hr.comp measurable_fst).prodMk measurable_snd
  have hu : Measurable u := (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  have he : P.map F = (P ⊗ₘ L).map G := h.history_joint hc hd hst I hI
  have hi : Integrable (fun p => u (G p)) (P ⊗ₘ L) := by
    refine Integrable.of_bound (hu.comp hn).aestronglyMeasurable (M*B) ?_
    refine Eventually.of_forall fun p => ?_
    change ‖g (r p.1) * f p.2‖ ≤ M*B
    rw [norm_mul]
    exact mul_le_mul (hb _) (hb' _) (norm_nonneg _) ((norm_nonneg _).trans (hb (r p.1)))
  change (∫ ω, u (F ω) ∂P) = _
  rw [← integral_map hm.aemeasurable hu.aestronglyMeasurable, he,
    integral_map hn.aemeasurable hu.aestronglyMeasurable, Measure.integral_compProd hi]
  simp only [u, G, L, r, Kernel.comap_apply, integral_const_mul]

end DufetelleMath.MeasureTheory
