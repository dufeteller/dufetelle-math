/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A Markov kernel and space-time bounds for a family of physical laws. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "X" => (ℝ × ℝ)

/-- Continuity of all set probabilities gives a Markov kernel whose
values are the prescribed laws at every date, including the endpoints. -/
theorem exists_cirPhysicalLawKernel (m : Θ → Measure X) (hm : ∀ t, IsProbabilityMeasure (m t))
    (h : ∀ s, MeasurableSet s → Continuous (fun t => (m t s).toReal)) :
    ∃ K : Kernel Θ X, IsMarkovKernel K ∧ ∀ t, K t = m t := by
  have hmeas : Measurable m := by
    refine Measure.measurable_of_measurable_coe m fun s hs => ?_
    have he : (fun t => ENNReal.ofReal (m t s).toReal) = fun t => m t s := by
      funext t
      let _ := hm t
      exact ENNReal.ofReal_toReal (measure_ne_top (m t) s)
    exact he ▸ (h s hs).measurable.ennreal_ofReal
  exact ⟨⟨m,hmeas⟩,⟨hm⟩,fun _ => rfl⟩

variable (σ : Measure (Icc (0 : ℝ) T)) [IsFiniteMeasure σ]
    (K : Kernel (Icc (0 : ℝ) T) X) [IsMarkovKernel K]
    (hc : Continuous (fun t => ∫ z, |z.2| ∂K t))
    (hi : ∀ t, Integrable (fun z => |z.2|) (K t))

include hc hi

/-- A continuous first absolute factor moment on the compact interval
controls the joint weight for every finite time measure. -/
theorem integrable_cirPhysicalLawKernel_weight :
    Integrable (fun z : Θ × X => 1 + |z.2.2|) (σ ⊗ₘ K) := by
  have h : Integrable (fun z : Θ × X => |z.2.2|) (σ ⊗ₘ K) := by
    have hm : Measurable (fun z : Θ × X => |z.2.2|) := (continuous_snd.snd.abs).measurable
    refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hi,?_⟩
    simpa only [Real.norm_eq_abs,abs_abs] using
      (hc.integrable_of_hasCompactSupport (μ := σ) (HasCompactSupport.of_compactSpace _))
  exact (integrable_const (1 : ℝ)).add h

/-- Drift and covariance entries with at most linear growth in the factor
are integrable for the joint law of time, log price and factor. -/
theorem integrable_cirPhysicalLawKernel_of_bound (F : Θ × X → ℝ) (B : ℝ)
    (hF : Measurable F)
    (hb : ∀ᵐ z ∂σ ⊗ₘ K, |F z| ≤ B * (1 + |z.2.2|)) :
    Integrable F (σ ⊗ₘ K) := by
  refine ((integrable_cirPhysicalLawKernel_weight σ K hc hi).const_mul B).mono'
    hF.aestronglyMeasurable ?_
  exact hb

end DufetelleMath.MathematicalFinance
