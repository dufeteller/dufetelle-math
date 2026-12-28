/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2MarkovKernel
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Uniqueness of kernels acting on every positive pivot density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- All the positive densities determine a finite kernel up to a single null
set of the starting reference, even if the pivot measure is larger. -/
theorem ae_eq_kernel_of_positiveL2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ Q : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure Q] (hac : Q ≪ μ)
    {K R : Kernel α β} [IsFiniteKernel K] [IsFiniteKernel R]
    (he : ∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) →
      K ∘ₘ Q.withDensity (fun z => ENNReal.ofReal (v z)) =
        R ∘ₘ Q.withDensity (fun z => ENNReal.ofReal (v z))) : K =ᵐ[Q] R := by
  apply Kernel.ae_eq_of_compProd_eq
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have h := density_indicator_event hac hA
  have ha := he _ h.1
  rw [h.2] at ha
  rw [Measure.compProd_apply_prod hA hB,Measure.compProd_apply_prod hA hB,
    ← Measure.bind_apply hB K.aemeasurable,← Measure.bind_apply hB R.aemeasurable,ha]

variable {ι α : Type*} [LinearOrder ι] [MeasurableSpace α] {μ : Measure α}

local notation "H" => (Lp ℝ 2 μ)
local notation "Op" => (H →L[ℝ] H)

/-- The kernels realize exactly the evolution of positive densities. Composition is
asserted almost everywhere for the initial reference. The absolute continuity
property allows this identity to be used after previous transitions. -/
structure IsL2KernelFlow (Q : ι → Measure α) (F : ι → ι → Op) (K : ι → ι → Kernel α α) : Prop where
  markov : ∀ s t, IsMarkovKernel (K s t)
  diagonal : ∀ s, K s s = Kernel.id
  transport : ∀ s t, s ≤ t → ∀ v : H, (∀ᵐ a ∂μ, 0 ≤ v a) →
    K s t ∘ₘ (Q s).withDensity (fun z => ENNReal.ofReal (v z)) =
      (Q t).withDensity (fun z => ENNReal.ofReal (F s t v z))
  dominated : ∀ s t, s ≤ t → K s t ∘ₘ Q s ≪ Q t
  compose : ∀ s t u, s ≤ t → t ≤ u → (K t u ∘ₖ K s t : Kernel α α) =ᵐ[Q s] K s u

/-- Every positive conservative L² evolution with continuous terminal integration
admits transition probabilities relative to the given time-dependent references. -/
theorem exists_L2KernelFlow [StandardBorelSpace α] [Nonempty α] [IsFiniteMeasure μ]
    (Q : ι → Measure α) [∀ t, IsFiniteMeasure (Q t)] (F : ι → ι → Op)
    (hac : ∀ t, Q t ≪ μ)
    (hL : ∀ t, ∃ L : H →L[ℝ] ℝ, ∀ v : H,
      Integrable (fun z => v z) (Q t) ∧ L v = ∫ z, v z ∂Q t)
    (hp : ∀ s t, s ≤ t → ∀ v : H, (∀ᵐ a ∂μ, 0 ≤ v a) → ∀ᵐ b ∂μ, 0 ≤ F s t v b)
    (hd : ∀ s, F s s = ContinuousLinearMap.id ℝ H)
    (hc : ∀ s t u, s ≤ t → t ≤ u → (F t u).comp (F s t) = F s u)
    (hm : ∀ s t, s ≤ t → ∀ v : H, (∫ z, F s t v z ∂Q t) = ∫ z, v z ∂Q s) :
    ∃ K : ι → ι → Kernel α α, IsL2KernelFlow Q F K := by
  have he (s t : ι) : ∃ K : Kernel α α, IsMarkovKernel K ∧ (s = t → K = Kernel.id) ∧
      (s ≤ t → ∀ v : H, (∀ᵐ a ∂μ, 0 ≤ v a) →
        K ∘ₘ (Q s).withDensity (fun z => ENNReal.ofReal (v z)) =
          (Q t).withDensity (fun z => ENNReal.ofReal (F s t v z))) := by
    rcases lt_trichotomy s t with h|h|h
    · obtain ⟨K,hK,hv⟩ := exists_kernel_of_positiveL2 (hac s) (hac t)
        (hL s).choose (hL t).choose (hL s).choose_spec (hL t).choose_spec
        (F s t) (hp s t h.le) (hm s t h.le)
      exact ⟨K,hK,fun e => (h.ne e).elim,fun _ => hv⟩
    · subst t
      refine ⟨Kernel.id,inferInstance,fun _ => rfl,fun _ v _ => ?_⟩
      rw [Measure.id_comp,hd]
      rfl
    exact ⟨Kernel.id,inferInstance,fun _ => rfl,fun hst => (h.not_ge hst).elim⟩
  choose K hK hdK ht using he
  refine ⟨K,hK,fun s => hdK s s rfl,ht,?_,?_⟩
  · intro s t h
    have hu := density_indicator_event (hac s) MeasurableSet.univ
    have eq := ht s t h _ hu.1
    rw [hu.2,Measure.restrict_univ] at eq
    rw [eq]
    exact withDensity_absolutelyContinuous _ _
  intro s t u hst htu
  have h₁ := hK s t
  have h₂ := hK t u
  have h₃ := hK s u
  refine ae_eq_kernel_of_positiveL2 (hac s) fun v hv => ?_
  rw [← Measure.comp_assoc,ht s t hst v hv,ht t u htu _ (hp s t hst v hv),
    ht s u (hst.trans htu) v hv,← hc s t u hst htu]
  rfl

end DufetelleMath.MeasureTheory
