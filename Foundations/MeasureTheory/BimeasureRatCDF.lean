/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.Disintegration.CDFToKernel

/-! Rational distribution functions from finite laws indexed by measurable events. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {f : α → ℚ → ℝ}

private theorem eventLaw_integrable_unit {g : α → ℝ} (hg : Measurable g)
    (hb : ∀ a, g a ∈ Icc (0 : ℝ) 1) : Integrable g μ := by
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb a).1]
  exact (hb a).2

private theorem eventLaw_iInf {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hf : Measurable f) (hb : ∀ a q, f a q ∈ Icc (0 : ℝ) 1)
    (hρ : ∀ q : ℚ, (∫ a, f a q ∂μ) = ρ.real (Iic (q : ℝ)))
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [Countable ι] (t : ι → ℚ) (ht : Monotone t)
    {g : α → ℝ} (hg : Integrable g μ) (hl : ∀ a i, g a ≤ f a (t i))
    (he : (∫ a, g a ∂μ) = ρ.real (⋂ i, Iic (t i : ℝ))) :
    ∀ᵐ a ∂μ, ⨅ i, f a (t i) = g a := by
  let G (a : α) := ⨅ i, f a (t i)
  have hlo (a : α) : g a ≤ G a := le_ciInf (hl a)
  have hhi (a : α) (i : ι) : G a ≤ f a (t i) :=
    ciInf_le ⟨0, forall_mem_range.mpr fun j => (hb a (t j)).1⟩ i
  have hG : Integrable G μ :=
    eventLaw_integrable_unit (Measurable.iInf fun i => measurable_pi_iff.mp hf (t i))
      (fun a => ⟨le_ciInf fun i => (hb a (t i)).1,
        (hhi a (Classical.arbitrary ι)).trans (hb a _).2⟩)
  refine ((integral_eq_iff_of_ae_le hg hG (ae_of_all _ hlo)).mp ?_).symm
  refine le_antisymm (integral_mono hg hG hlo) ?_
  have hI : Monotone (fun i => Iic (t i : ℝ)) := (Rat.cast_mono.comp ht).Iic
  rw [he, measureReal_def, hI.measure_iInter (fun _ => nullMeasurableSet_Iic)
    ⟨Classical.arbitrary ι, measure_ne_top ρ _⟩, ENNReal.toReal_iInf (fun _ => measure_ne_top ρ _)]
  refine le_ciInf fun i => ?_
  have hi : Integrable (fun a => f a (t i)) μ :=
    eventLaw_integrable_unit (measurable_pi_iff.mp hf (t i)) (fun a => hb a _)
  exact (integral_mono hG hi fun a => hhi a i).trans_eq (hρ (t i))

private theorem eventLaw_iSup {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hf : Measurable f) (hb : ∀ a q, f a q ∈ Icc (0 : ℝ) 1)
    (hmass : ρ univ = μ univ)
    (hρ : ∀ q : ℚ, (∫ a, f a q ∂μ) = ρ.real (Iic (q : ℝ))) :
    ∀ᵐ a ∂μ, ⨆ q, f a q = 1 := by
  let G (a : α) := ⨆ q, f a q
  have hlo (a : α) (q : ℚ) : f a q ≤ G a :=
    le_ciSup ⟨1, forall_mem_range.mpr fun r => (hb a r).2⟩ q
  have hhi (a : α) : G a ≤ 1 := ciSup_le fun q => (hb a q).2
  have hG : Integrable G μ :=
    eventLaw_integrable_unit (Measurable.iSup fun q => measurable_pi_iff.mp hf q)
      (fun a => ⟨(hb a 0).1.trans (hlo a 0), hhi a⟩)
  have hi : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const _
  refine (integral_eq_iff_of_ae_le hG hi (ae_of_all _ hhi)).mp ?_
  refine le_antisymm (integral_mono hG hi hhi) ?_
  have hI : Monotone (fun q : ℚ => Iic (q : ℝ)) := Rat.cast_mono.Iic
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ← hmass, ← Real.iUnion_Iic_rat,
    hI.measure_iUnion, ENNReal.toReal_iSup (fun _ => measure_ne_top ρ _)]
  refine ciSup_le fun q => ?_
  have hq : Integrable (fun a => f a q) μ :=
    eventLaw_integrable_unit (measurable_pi_iff.mp hf q) (fun a => hb a _)
  exact (hρ q).symm.trans_le (integral_mono hq hG fun a => hlo a q)

/-- Monotone rational conditional probabilities are Stieltjes points almost everywhere
when their event integrals agree with finite laws of the corresponding masses. -/
theorem ae_ratStieltjesPoint_of_eventLaws
    (hf : Measurable f) (hb : ∀ a q, f a q ∈ Icc (0 : ℝ) 1) (hm : ∀ a, Monotone (f a))
    (h : ∀ A : Set α, MeasurableSet A → ∃ ρ : Measure ℝ, ρ univ = μ A ∧
      ∀ q : ℚ, (∫ a in A, f a q ∂μ) = ρ.real (Iic (q : ℝ))) :
    ∀ᵐ a ∂μ, ProbabilityTheory.IsRatStieltjesPoint f a := by
  obtain ⟨ρ, hmass, hρ⟩ := h univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hρ
  let _ : IsFiniteMeasure ρ := ⟨hmass.trans_lt (measure_lt_top μ univ)⟩
  have hbot : ∀ᵐ a ∂μ, ⨅ q, f a q = 0 := by
    refine eventLaw_iInf hf hb hρ id monotone_id (integrable_const 0)
      (fun a q => (hb a q).1) ?_
    simp only [id_eq, Real.iInter_Iic_rat, measureReal_empty, integral_zero]
  have hright : ∀ᵐ a ∂μ, ∀ q : ℚ, ⨅ r : Ioi q, f a r = f a q := by
    rw [ae_all_iff]
    intro q
    have hi : Integrable (fun a => f a q) μ :=
      eventLaw_integrable_unit (measurable_pi_iff.mp hf q) (fun a => hb a q)
    refine eventLaw_iInf hf hb hρ (fun r : Ioi q => r.val) (fun _ _ hle => hle)
      hi (fun a r => hm a r.prop.le) ?_
    rw [hρ]
    congr 1
    ext x
    simp only [mem_iInter, mem_Iic, Subtype.forall, mem_Ioi]
    refine ⟨fun hx r hr => hx.trans (by exact_mod_cast hr.le),
      fun hx => le_of_forall_lt_rat_imp_le fun r hr => hx r ?_⟩
    exact_mod_cast hr
  filter_upwards [eventLaw_iSup hf hb hmass hρ, hbot, hright] with a ha hb₀ hr
  refine ⟨hm a, ?_, ?_, hr⟩
  · rw [← ha]
    exact tendsto_atTop_ciSup (hm a) ⟨1, forall_mem_range.mpr fun q => (hb a q).2⟩
  · rw [← hb₀]
    exact tendsto_atBot_ciInf (hm a) ⟨0, forall_mem_range.mpr fun q => (hb a q).1⟩

end DufetelleMath.MeasureTheory
