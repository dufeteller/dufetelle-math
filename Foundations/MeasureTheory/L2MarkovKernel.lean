/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.EventLaws
import Foundations.MeasureTheory.L2PositiveFunctional
import Foundations.MeasureTheory.L2TerminalEvent

/-! Markov realization of a positive mass-preserving map between real L² spaces. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ Q : Measure α} {ν R : Measure β}

/-- An event evaluated against the propagated density is a positive functional.
The representation is needed only on nonnegative densities. -/
private theorem eventFunctional_of_terminal (hac : Q ≪ μ)
    (L : Lp ℝ 2 μ →L[ℝ] ℝ)
    (hl : ∀ v : Lp ℝ 2 μ, Integrable (fun z => v z) Q ∧ L v = ∫ z, v z ∂Q)
    {A : Set α} (hA : MeasurableSet A) :
    ∃ M : Lp ℝ 2 μ →L[ℝ] ℝ, ∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) →
      0 ≤ M v ∧ Q.withDensity (fun z => ENNReal.ofReal (v z)) A = ENNReal.ofReal (M v) := by
  let f : α → ℝ := A.indicator 1
  have hf : Measurable f := measurable_one.indicator hA
  have hb (a : α) : f a ∈ Icc (0:ℝ) 1 := by
    by_cases h : a ∈ A <;> simp [f,h]
  obtain ⟨M,hM,_⟩ := exists_eventL2_of_terminal hac L hl hf hb
  refine ⟨M,fun v hv => ⟨(hM v hv).1,?_⟩⟩
  have he : (fun a => ENNReal.ofReal (f a)) = A.indicator 1 := by
    ext a
    by_cases h : a ∈ A <;> simp [f,h]
  exact ((congrArg (fun g => ∫⁻ a, g a ∂Q.withDensity (fun z => ENNReal.ofReal (v z)))
    he).trans (lintegral_indicator_one hA)).symm.trans (hM v hv).2

private theorem kernelFunctional_of_terminal (hac : Q ≪ μ)
    (L : Lp ℝ 2 μ →L[ℝ] ℝ)
    (hl : ∀ v : Lp ℝ 2 μ, Integrable (fun z => v z) Q ∧ L v = ∫ z, v z ∂Q)
    (K : Kernel α β) [IsMarkovKernel K] {B : Set β} (hB : MeasurableSet B) :
    ∃ M : Lp ℝ 2 μ →L[ℝ] ℝ, ∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) →
      0 ≤ M v ∧ (K ∘ₘ Q.withDensity (fun z => ENNReal.ofReal (v z))) B = ENNReal.ofReal (M v) := by
  let f (z : α) := (K z B).toReal
  have hf : Measurable f := (K.measurable_coe hB).ennreal_toReal
  have hb (a : α) : f a ∈ Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := K a))).trans_eq
      ENNReal.toReal_one
  obtain ⟨M,hM,_⟩ := exists_eventL2_of_terminal hac L hl hf hb
  refine ⟨M,fun v hv => ⟨(hM v hv).1,?_⟩⟩
  rw [Measure.bind_apply hB K.aemeasurable,← (hM v hv).2]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (measure_ne_top (K a) B)).symm

variable [IsFiniteMeasure μ]

/-- A pivot indicator restricts any absolutely continuous starting law. -/
theorem density_indicator_event (hac : Q ≪ μ) {A : Set α} (hA : MeasurableSet A) :
    let v := indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℝ)
    (∀ᵐ a ∂μ, 0 ≤ v a) ∧ Q.withDensity (fun z => ENNReal.ofReal (v z)) = Q.restrict A := by
  have h := @indicatorConstLp_coeFn _ _ _ 2 μ _ A hA (measure_ne_top μ A) (1:ℝ)
  constructor
  · filter_upwards [h] with a ha
    rw [ha]
    by_cases ha' : a ∈ A <;> simp [ha']
  · refine (withDensity_congr_ae ?_).trans (withDensity_indicator_one hA)
    filter_upwards [hac.ae_eq h] with a ha
    rw [ha]
    by_cases ha' : a ∈ A <;> simp [ha']

omit [IsFiniteMeasure μ] in
private theorem total_mass_density (hac : Q ≪ μ) (v : Lp ℝ 2 μ) (hv : ∀ᵐ a ∂μ, 0 ≤ v a)
    (hi : Integrable (fun z => v z) Q) :
    Q.withDensity (fun z => ENNReal.ofReal (v z)) univ = ENNReal.ofReal (∫ z, v z ∂Q) := by
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal hi (hv.filter_mono hac.ae_le)]

variable [StandardBorelSpace β] [Nonempty β] [IsFiniteMeasure Q]

/-- A single kernel transports every nonnegative pivot density, with no bound
or normalization on the input. The reference measures may change with the step. -/
theorem exists_kernel_of_positiveL2 (hac : Q ≪ μ) (hbc : R ≪ ν)
    (L : Lp ℝ 2 μ →L[ℝ] ℝ) (M : Lp ℝ 2 ν →L[ℝ] ℝ)
    (hl : ∀ v : Lp ℝ 2 μ, Integrable (fun z => v z) Q ∧ L v = ∫ z, v z ∂Q)
    (hm : ∀ v : Lp ℝ 2 ν, Integrable (fun z => v z) R ∧ M v = ∫ z, v z ∂R)
    (F : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν)
    (hp : ∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) → ∀ᵐ b ∂ν, 0 ≤ F v b)
    (hs : ∀ v : Lp ℝ 2 μ, (∫ z, F v z ∂R) = ∫ z, v z ∂Q) :
    ∃ K : Kernel α β, IsMarkovKernel K ∧ ∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) →
      K ∘ₘ Q.withDensity (fun z => ENNReal.ofReal (v z)) =
        R.withDensity (fun z => ENNReal.ofReal (F v z)) := by
  classical
  let i (A : Set α) := if hA : MeasurableSet A then
    indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℝ) else 0
  have hi' (A : Set α) (hA : MeasurableSet A) :
      i A = indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℝ) := by simp [i,hA]
  have hi (A : Set α) (hA : MeasurableSet A) :
      (∀ᵐ a ∂μ, 0 ≤ i A a) ∧ Q.withDensity (fun z => ENNReal.ofReal (i A z)) = Q.restrict A := by
    rw [hi' A hA]
    exact density_indicator_event hac hA
  let N (A : Set α) := R.withDensity (fun z => ENNReal.ofReal (F (i A) z))
  have hN (A : Set α) (hA : MeasurableSet A) : N A univ = Q A := by
    have h := (hi A hA).1
    unfold N
    rw [total_mass_density hbc _ (hp _ h) (hm _).1, hs,
      ← total_mass_density hac _ h (hl _).1,(hi A hA).2,Measure.restrict_apply_univ]
  have hν (B : Set β) (hB : MeasurableSet B) :
      ∃ ρ : Measure α, ∀ A, MeasurableSet A → ρ A = N A B := by
    obtain ⟨P,hP⟩ := eventFunctional_of_terminal hbc M hm hB
    obtain ⟨ρ,hρ⟩ := exists_eventMeasure_of_positiveL2 (P.comp F)
      (fun v hv => (hP _ (hp v hv)).1)
    refine ⟨ρ,fun A hA => ?_⟩
    refine Eq.trans ?_ (hP _ (hp _ (hi A hA).1)).2.symm
    rw [hi' A hA]
    exact hρ A hA
  obtain ⟨K,hK,he⟩ := exists_kernel_of_eventLaws N hN hν
  refine ⟨K,hK,fun v hv => ?_⟩
  ext1 B hB
  obtain ⟨P,hP⟩ := eventFunctional_of_terminal hbc M hm hB
  obtain ⟨U,hU⟩ := kernelFunctional_of_terminal hac L hl K hB
  have hu : U = P.comp F := by
    refine eq_of_indicatorConstLp _ _ fun A hA => ?_
    have h := (hi A hA).1
    have heq : ENNReal.ofReal (U (i A)) = ENNReal.ofReal (P (F (i A))) := by
      rw [← (hU _ h).2,(hi A hA).2,he A hA]
      exact (hP _ (hp _ h)).2
    have ht := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (hU _ h).1,ENNReal.toReal_ofReal (hP _ (hp _ h)).1] at ht
    rw [hi' A hA] at ht
    exact ht
  rw [(hU v hv).2,hu,(hP _ (hp v hv)).2]
  rfl

end DufetelleMath.MeasureTheory
