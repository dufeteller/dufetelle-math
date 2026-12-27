/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Markov kernels realizing event measures from rational distribution functions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Rational half-line identities determine all the event measures by a single Markov kernel.
Exceptional points are filled in by the measurable Stieltjes construction. -/
theorem exists_kernel_of_eventRatCDF [IsFiniteMeasure μ] (N : Set α → Measure ℝ)
    (hm : ∀ A, MeasurableSet A → N A univ = μ A)
    (f : α → ℚ → ℝ) (hf : Measurable f) (hgood : ∀ᵐ a ∂μ, IsRatStieltjesPoint f a)
    (he : ∀ A : Set α, MeasurableSet A → ∀ q : ℚ,
      (∫ a in A, f a q ∂μ) = (N A).real (Iic (q : ℝ))) :
    ∃ K : Kernel α ℝ, IsMarkovKernel K ∧ ∀ A, MeasurableSet A → K ∘ₘ (μ.restrict A) = N A := by
  let K : Kernel α ℝ := ⟨fun a => (stieltjesOfMeasurableRat f hf a).measure,
    measurable_measure_stieltjesOfMeasurableRat hf⟩
  have hK : IsMarkovKernel K := ⟨fun a => ⟨measure_stieltjesOfMeasurableRat_univ hf a⟩⟩
  refine ⟨K,hK,fun A hA => ?_⟩
  have hN : IsFiniteMeasure (N A) := ⟨by rw [hm A hA]; exact measure_lt_top _ _⟩
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_
  · intro B hB
    obtain ⟨q,rfl⟩ := mem_iUnion.mp hB
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [measureReal_def,Measure.bind_apply measurableSet_Iic K.aemeasurable,
      ← integral_toReal (K.measurable_coe measurableSet_Iic).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _),← he A hA q]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hgood] with a ha
    change ((stieltjesOfMeasurableRat f hf a).measure (Iic (q : ℝ))).toReal = f a q
    rw [measure_stieltjesOfMeasurableRat_Iic,ENNReal.toReal_ofReal
      (stieltjesOfMeasurableRat_nonneg hf a _),stieltjesOfMeasurableRat_eq,
      toRatCDF_of_isRatStieltjesPoint ha]
  · rw [Measure.comp_apply_univ,Measure.restrict_apply_univ,hm A hA]

/-- Pull a realization of the embedded event measures back along a measurable
left inverse. This applies in particular to a nonempty standard Borel space. -/
theorem exists_kernel_of_eventMap {β : Type*} [MeasurableSpace β] [Nonempty β]
    (N : Set α → Measure β) {f : β → ℝ} (hf : MeasurableEmbedding f)
    (K : Kernel α ℝ) (hK : IsMarkovKernel K)
    (he : ∀ A, MeasurableSet A → K ∘ₘ (μ.restrict A) = (N A).map f) :
    ∃ K' : Kernel α β, IsMarkovKernel K' ∧ ∀ A, MeasurableSet A → K' ∘ₘ (μ.restrict A) = N A := by
  refine ⟨K.map hf.invFun,Kernel.IsMarkovKernel.map K hf.measurable_invFun,fun A hA => ?_⟩
  rw [← Measure.map_comp _ _ hf.measurable_invFun,he A hA,
    Measure.map_map hf.measurable_invFun hf.measurable,hf.leftInverse_invFun.id,Measure.map_id]

end DufetelleMath.MeasureTheory
