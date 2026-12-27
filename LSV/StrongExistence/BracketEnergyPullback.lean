/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FiniteEnergyPullback
import LSV.LocalizedVariableBracketFiniteEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- Pullback of the actual Itô completion under a law-preserving adapted
map, with the same driving noise almost surely. The random bracket density and the stochastic sums use the same pullback. -/
theorem IsUniformGridBracketDensityItoIntegral.pullback
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {θ F : ℝ → Ω → ℝ}
    {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ F J)
    (hθ : Measurable (fun w : ℝ × Ω => θ w.1 w.2))
    (hW : ∀ t,Measurable (W t))
    (X : Ω' → Ω) (hX : Measurable X) (hlaw : HasLaw X μ ν)
    (hpast : ∀ t,Measurable[𝒢 t,ℱ t] X)
    (V : Icc (0:ℝ) d.T → Ω' → ℝ)
    (hnoise : ∀ᵐ ω ∂ν,∀ t,W t (X ω)=V t ω) :
    d.IsUniformGridBracketDensityItoIntegral hT ν 𝒢 V
      (fun s ω => θ s (X ω)) (fun s ω => F s (X ω)) (fun t ω => J t (X ω)) := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  refine ⟨hJ.integrand_measurable.comp (measurable_fst.prodMk (hX.comp measurable_snd)),
    ?_,fun t => hlaw.memLp_comp (hJ.integral_memLp t),?_⟩
  · obtain ⟨E,hE⟩ := hJ.integrand_bounded
    exact ⟨E,fun s ω => hE s (X ω)⟩
  · refine ⟨fun n k ω => H n k (X ω),C,hC,
      fun n k => (hHa n k).comp_measurable (hpast _),
      fun n k ω => hHb n k (X ω),?_,?_⟩
    · have he (n : ℕ) :
          (∫ ω,(∫ s in Ioc 0 d.T,
            (d.uniformStepField n (fun k ω => H n k (X ω)) s ω-F s (X ω))^2 * θ s (X ω)) ∂ν)=
          (∫ z,(∫ s in Ioc 0 d.T,(d.uniformStepField n (H n) s z-F s z)^2 * θ s z) ∂μ) := by
        have hm := ((d.uniformStepField_measurable n (H n)
          (fun k => ((hHa n k).mono (ℱ.le _)).measurable)).sub
            hJ.integrand_measurable).pow_const 2
        exact hlaw.integral_comp (hm.mul hθ).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      simpa only [he] using hHe
    · intro t
      have he (n : ℕ) :
          (∫ ω,(elementaryMartingaleProcess V (d.scalarNormalizationGrid hT n)
            (fun k ω => H n k (X ω)) (n+1) t ω-J t (X ω))^2 ∂ν)=
          (∫ z,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
            (H n) (n+1) t z-J t z)^2 ∂μ) := by
        have hm : Measurable (elementaryMartingaleProcess W
            (d.scalarNormalizationGrid hT n) (H n) (n+1) t) := by
          unfold elementaryMartingaleProcess elementaryMartingaleSegment
          apply Finset.measurable_sum
          intro k hk
          exact ((hHa n k).mono (ℱ.le _)).measurable.mul ((hW _).sub (hW _))
        calc
          _ = ∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
              (H n) (n+1) t (X ω)-J t (X ω))^2 ∂ν := by
            apply integral_congr_ae
            filter_upwards [hnoise] with ω hω
            simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,hω]
          _ = _ := hlaw.integral_comp
            ((hm.aestronglyMeasurable.sub (hJ.integral_memLp t).aestronglyMeasurable).pow 2)
      simpa only [he] using hHl t


/-- The probability-time map preserves the actual weighted energy measure. -/
theorem bracketEnergy_hasLaw
    (d : OriginalLSVCoefficientValues) {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (θ : ℝ → Ω → ℝ) (hθ : Measurable (fun w : ℝ × Ω => θ w.1 w.2))
    (X : Ω' → Ω) (hX : Measurable X) (hLaw : HasLaw X μ ν) :
    HasLaw (fun w : Ω' × ℝ => (X w.1, w.2))
      (d.bracketEnergyMeasure μ θ) (d.bracketEnergyMeasure ν (fun s ω => θ s (X ω))) := by
  let A : Ω' × ℝ → Ω × ℝ := Prod.map X id
  have hA : Measurable A := hX.prodMap measurable_id
  let τ : Measure ℝ := volume.restrict (Ioc 0 d.T)
  have he : (ν.prod τ).map A = μ.prod τ := (time_product_hasLaw μ ν τ X hX hLaw).map_eq
  let f : Ω × ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (θ w.2 w.1)
  have hf : Measurable f := (hθ.comp measurable_swap).ennreal_ofReal
  refine ⟨hA.aemeasurable, ?_⟩
  change ((ν.prod τ).withDensity (f ∘ A)).map A = (μ.prod τ).withDensity f
  ext s hs
  rw [Measure.map_apply hA hs, withDensity_apply _ (hA hs), withDensity_apply _ hs,
    ← lintegral_indicator (hA hs), ← lintegral_indicator hs, ← he,
    lintegral_map (hf.indicator hs) hA]
  rfl

set_option maxHeartbeats 800000 in
/-- Pullback of finite-energy integrals with a random bracket density. The
identity operates on the coefficients, driving process and integral itself. -/
theorem IsFiniteBracketEnergyItoIntegral.pullback
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {θ F : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J)
    (hθ : Measurable (fun w : ℝ × Ω => θ w.1 w.2)) (hW : ∀ t, Measurable (W t))
    (X : Ω' → Ω) (hX : Measurable X) (hLaw : HasLaw X μ ν)
    (hpast : ∀ t, Measurable[𝒢 t,ℱ t] X) (V : Icc (0 : ℝ) d.T → Ω' → ℝ)
    (hnoise : ∀ᵐ ω ∂ν, ∀ t, W t (X ω) = V t ω) :
    d.IsFiniteBracketEnergyItoIntegral hT ν 𝒢 V
      (fun s ω => θ s (X ω)) (fun s ω => F s (X ω)) (fun t ω => J t (X ω)) := by
  have hprod := d.bracketEnergy_hasLaw θ hθ X hX hLaw
  obtain ⟨Fn, Jn, hJn, hJa, hFe, hJe⟩ := hJ.approximation
  refine ⟨hJ.integrand_measurable.comp (measurable_fst.prodMk (hX.comp measurable_snd)),
    hprod.memLp_comp hJ.integrand_memLp, fun t => hLaw.memLp_comp (hJ.integral_memLp t),
    (fun n s ω => Fn n s (X ω)), (fun n t ω => Jn n t (X ω)),
    (fun n => (hJn n).pullback hθ hW X hX hLaw hpast V hnoise),
    (fun n t => (hJa n t).comp_measurable (hpast t)), ?_, ?_⟩
  · have he (n : ℕ) :
        (∫ w : Ω' × ℝ, (Fn n w.2 (X w.1) - F w.2 (X w.1))^2
          ∂d.bracketEnergyMeasure ν (fun s ω => θ s (X ω))) =
        ∫ w : Ω × ℝ, (Fn n w.2 w.1 - F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ :=
      hprod.integral_comp ((((hJn n).integrand_measurable.comp measurable_swap).sub
        (hJ.integrand_measurable.comp measurable_swap)).pow_const 2).aestronglyMeasurable
    simpa only [he] using hFe
  · intro t
    have he (n : ℕ) : (∫ ω, (Jn n t (X ω) - J t (X ω))^2 ∂ν) =
        ∫ z, (Jn n t z - J t z)^2 ∂μ :=
      hLaw.integral_comp (((hJn n).integral_memLp t).aestronglyMeasurable.sub
        (hJ.integral_memLp t).aestronglyMeasurable |>.pow 2)
    simpa only [he] using hJe t

end LSV.OriginalLSVCoefficientValues
