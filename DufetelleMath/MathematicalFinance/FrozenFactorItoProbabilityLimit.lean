/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedPredictableDensity
import LSV.UniformGridItoApproximation
import LSV.MeanSquareMeasurableFactor
import Foundations.MeasureTheory.ProductFiberConvergence
import DufetelleMath.MathematicalFinance.DeterministicItoGaussianProcess

/-! Canonical bounded Itô sums and their identification on factor fibers. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LSV.OriginalLSVCoefficientValues

/-- The actual canonical sums based on delayed averages of a bounded
progressive integrand converge in probability at every fixed date. -/
theorem IsUniformGridItoIntegral.tendstoInMeasure_predictablePastAverage
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le U) J)
    (hJM : Martingale J ℱ μ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ) (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (hU : IsStronglyProgressive ℱ U) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ t ω, |U t ω| ≤ C) (t : Icc (0 : ℝ) d.T) :
    TendstoInMeasure μ (fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
      (d.predictablePastAverage hT.le U n) (n+1) t) atTop (J t) := by
  let H := d.predictablePastAverage hT.le U
  have hHa (n k : ℕ) : StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H n k) :=
    d.predictablePastAverage_adapted hT.le ℱ U hU n k
  have hHb (n k : ℕ) (ω : Ω) : |H n k ω| ≤ C := d.predictablePastAverage_bound hT U C hC hB n k ω
  obtain ⟨r,_,hr,hLe⟩ := hJ.uniform_approximation_error (hT := hT) hJM hW hQ hW₂ H
    (fun _ => C) (fun _ => hC) hHa hHb
    (d.predictablePastAverage_energy_tendsto hT μ ℱ U hU C hC hB)
  refine tendstoInMeasure_of_square_error μ _ (J t) (fun n => ?_) r hr (fun n => hLe n t)
  have hS₂ := elementaryMartingaleProcess_memLp_two μ W hW₂ (d.scalarNormalizationGrid hT.le n)
    (H n) (n+1) (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) C (fun k _ => hHb n k) t
  exact hS₂.sub (hJ.integral_memLp t)

/-- On a product space, bounded factor-dependent Itô integrals identify
fiberwise with the deterministic-integrand integrals for the frozen
factor. For a countable family the identification holds simultaneously
for all its continuous paths, outside a null set in almost every fiber. -/
theorem exists_bounded_factor_Ito_frozen_gaussian_versions
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace (A × Ω)))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (hWp : Martingale (fun t (z : A × Ω) => W t z.2) 𝒢 (ν.prod μ))
    (hQp : Martingale (fun t (z : A × Ω) => (W t z.2)^2-t.val) 𝒢 (ν.prod μ))
    (hW₂p : ∀ t, MemLp (fun z : A × Ω => W t z.2) 2 (ν.prod μ))
    (f : E → Icc (0 : ℝ) d.T → A → ℝ)
    (hfm : ∀ e a, Measurable (fun t => f e t a))
    (hf : ∀ e, IsStronglyProgressive 𝒢 (fun t (z : A × Ω) => f e t z.1))
    (C : E → ℝ) (hC : ∀ e, 0 ≤ C e) (hB : ∀ e t a, |f e t a| ≤ C e)
    (J : E → Icc (0 : ℝ) d.T → A × Ω → ℝ)
    (hJM : ∀ e, Martingale (J e) 𝒢 (ν.prod μ))
    (hJc : ∀ e, ∀ᵐ z ∂ν.prod μ, Continuous (J e · z))
    (hJ : ∀ e, d.IsUniformGridItoIntegral hT.le (ν.prod μ) 𝒢 (fun t (z : A × Ω) => W t z.2)
      (fun s z => f e (scalarTimeClamp d.T hT.le s) z.1) (J e)) :
    let I := Icc (0 : ℝ) d.T
    ∃ K : A → E → I → Ω → ℝ,
      (∀ a, IsGaussianProcess (fun i : E × I => K a i.1 i.2) μ ∧
        ∀ e, Martingale (K a e) ℱ μ ∧
          d.IsUniformGridItoIntegral hT.le μ ℱ W
            (fun s _ => f e (scalarTimeClamp d.T hT.le s) a) (K a e)) ∧
      ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ e t, J e t (a,ω) = K a e t ω := by
  intro I
  let Wp := fun (t : I) (z : A × Ω) => W t z.2
  let U := fun (e : E) (t : I) (z : A × Ω) => f e t z.1
  let Uf := fun (a : A) (e : E) (t : I) (_ : Ω) => f e t a
  let grid := d.scalarNormalizationGrid hT.le
  let S := fun (n : ℕ) (e : E) (t : I) => elementaryMartingaleProcess Wp (grid n)
    (d.predictablePastAverage hT.le (U e) n) (n+1) t
  have hK (a : A) := d.exists_deterministic_Ito_gaussian_continuous_process hT μ ℱ W hW hQ hWg hWc
    (fun e t => f e t a) (fun e => hfm e a) C hC (fun e t => hB e t a)
  choose K hKI hKg using hK
  have hW₂ (t : I) : MemLp (W t) 2 μ := (hWg.hasGaussianLaw_eval t).memLp_two
  have hUf (a : A) (e : E) : IsStronglyProgressive ℱ (Uf a e) := by
    intro t
    exact ((hfm e a).comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  have hSm (n : ℕ) (e : E) (t : I) : Measurable (S n e t) := by
    let H := d.predictablePastAverage hT.le (U e) n
    have hHa := d.predictablePastAverage_adapted hT.le 𝒢 (U e) (hf e) n
    have hHb : ∀ k z, |H k z| ≤ C e :=
      d.predictablePastAverage_bound hT (U e) (C e) (hC e) (fun t z => hB e t z.1) n
    have hSM := elementaryMartingaleProcess_martingale (ν.prod μ) 𝒢 Wp hWp hW₂p (grid n)
      (d.scalarNormalizationGrid_monotone hT n) H hHa (C e) hHb (n+1)
    exact ((hSM.stronglyMeasurable t).mono (𝒢.le t)).measurable
  have hSP (e : E) (t : I) : TendstoInMeasure (ν.prod μ) (fun n => S n e t) atTop (J e t) :=
    (hJ e).tendstoInMeasure_predictablePastAverage (hT := hT) (hJM e) hWp hQp hW₂p
      (hf e) (C e) (hC e) (fun t z => hB e t z.1) t
  have hSF (a : A) (e : E) (t : I) : TendstoInMeasure μ (fun n ω => S n e t (a,ω)) atTop (K a e t) := by
    have h := (hKI a e).2.2.tendstoInMeasure_predictablePastAverage (hT := hT) (hKI a e).1 hW hQ hW₂
      (hUf a e) (C e) (hC e) (fun t _ => hB e t a) t
    exact h
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable D := hDc.to_subtype
  have hEq := DufetelleMath.MeasureTheory.ae_eq_fiber_limits_of_tendstoInMeasure ν μ
    (E := E × D) (fun n i => S n i.1 i.2.val) (fun i => J i.1 i.2.val)
    (fun a i => K a i.1 i.2.val) (fun n i => hSm n i.1 i.2.val)
    (fun i => hSP i.1 i.2.val) (fun a i => hSF a i.1 i.2.val)
  have hJcf : ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ e, Continuous (J e · (a,ω)) :=
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hJc)
  refine ⟨K,fun a => ⟨hKg a,fun e => ⟨(hKI a e).1,(hKI a e).2.2⟩⟩,?_⟩
  filter_upwards [hEq,hJcf] with a ha hJca
  have hKca : ∀ᵐ ω ∂μ, ∀ e, Continuous (K a e · ω) :=
    ae_all_iff.mpr (fun e => (hKI a e).2.1)
  filter_upwards [ae_all_iff.mpr ha,hJca,hKca] with ω hω hJω hKω
  intro e t
  have he : EqOn (fun s => J e s (a,ω)) (fun s => K a e s ω) D :=
    fun s hs => hω (e,⟨s,hs⟩)
  exact he.closure (hJω e) (hKω e) (hDd t)

end LSV.OriginalLSVCoefficientValues
