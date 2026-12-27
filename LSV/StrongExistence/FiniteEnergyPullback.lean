/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoCompletion
import LSV.UniformGridItoTransport
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The probability-time product law is transported by an adapted pullback.
    No independence of the solution and the noise is asserted. -/
theorem time_product_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [SFinite τ] (X : Ω' → Ω) (hX : Measurable X)
    (hLaw : HasLaw X μ ν) :
    HasLaw (fun w : Ω' × ℝ => (X w.1, w.2)) (μ.prod τ) (ν.prod τ) := by
  refine ⟨(hX.prodMap measurable_id).aemeasurable, ?_⟩
  change (ν.prod τ).map (Prod.map X id) = μ.prod τ
  rw [← Measure.map_prod_map ν τ hX measurable_id, hLaw.map_eq, Measure.map_id]

/-- Pullback of finite-energy Itô completion, using the existing bounded
    completion theorem at every approximating level. Adaptation is required
    for the actual map, not inferred from equality of laws. -/
theorem finite_energy_pullback
    {d : LSV.OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT μ ℱ W F J)
    (hW : ∀ t, Measurable (W t))
    (X : Ω' → Ω) (hX : Measurable X) (hLaw : HasLaw X μ ν)
    (hpast : ∀ t, Measurable[𝒢 t,ℱ t] X)
    (V : Icc (0:ℝ) d.T → Ω' → ℝ)
    (hnoise : ∀ᵐ ω ∂ν, ∀ t, W t (X ω) = V t ω) :
    d.IsFiniteEnergyItoIntegral hT ν 𝒢 V
      (fun s ω => F s (X ω)) (fun t ω => J t (X ω)) := by
  let τ : Measure ℝ := volume.restrict (Ioc 0 d.T)
  have hprod := time_product_hasLaw μ ν τ X hX hLaw
  obtain ⟨Fn, Jn, hJn, hJa, hFe, hJe⟩ := hJ.approximation
  refine ⟨hJ.integrand_measurable.comp (measurable_fst.prodMk (hX.comp measurable_snd)),
    hprod.memLp_comp hJ.integrand_memLp, fun t => hLaw.memLp_comp (hJ.integral_memLp t),
    (fun n s ω => Fn n s (X ω)), (fun n t ω => Jn n t (X ω)),
    (fun n => (hJn n).pullback hW X hX hLaw hpast V hnoise),
    (fun n t => (hJa n t).comp_measurable (hpast t)), ?_, ?_⟩
  · have he (n : ℕ) :
        (∫ w : Ω' × ℝ, (Fn n w.2 (X w.1) - F w.2 (X w.1))^2 ∂ν.prod τ) =
        ∫ w : Ω × ℝ, (Fn n w.2 w.1 - F w.2 w.1)^2 ∂μ.prod τ := by
      exact hprod.integral_comp ((((hJn n).integrand_measurable.comp measurable_swap).sub
        (hJ.integrand_measurable.comp measurable_swap)).pow_const 2).aestronglyMeasurable
    simpa only [he, τ] using hFe
  · intro t
    have he (n : ℕ) : (∫ ω, (Jn n t (X ω) - J t (X ω))^2 ∂ν) =
        ∫ z, (Jn n t z - J t z)^2 ∂μ :=
      hLaw.integral_comp (((hJn n).integral_memLp t).aestronglyMeasurable.sub
        (hJ.integral_memLp t).aestronglyMeasurable |>.pow 2)
    simpa only [he] using hJe t

end
end LSV
