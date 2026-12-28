/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Martingales and independent reserves on an independent factor-driver product. -/

open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- The product filtration reveals the factor coordinate from the start
and retains the given filtration on the driver coordinate. -/
def revealedFactorFiltration {A Ω I : Type*} [mA : MeasurableSpace A] [MeasurableSpace Ω] [Preorder I]
    (ℱ : Filtration I (inferInstance : MeasurableSpace Ω)) :
    Filtration I (inferInstance : MeasurableSpace (A × Ω)) where
  seq t := mA.prod (ℱ t)
  mono' _ _ hst := sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.mono hst))
  le' t := sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le t))

/-- An independent factor on the first coordinate can be revealed at
time zero without altering the martingale on the driver coordinate. -/
theorem martingale_revealedFactorFiltration
    {A Ω I : Type*} [mA : MeasurableSpace A] [MeasurableSpace Ω] [Preorder I]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration I (inferInstance : MeasurableSpace Ω)) {W : I → Ω → ℝ}
    (hW : Martingale W ℱ μ) :
    Martingale (fun t (z : A × Ω) => W t z.2) (revealedFactorFiltration ℱ) (ν.prod μ) := by
  let 𝒢 : Filtration I (inferInstance : MeasurableSpace (A × Ω)) := revealedFactorFiltration ℱ
  have ha (t : I) : StronglyMeasurable[𝒢 t] (fun z : A × Ω => W t z.2) := by
    change StronglyMeasurable[mA.prod (ℱ t)] (fun z : A × Ω => W t z.2)
    exact (hW.stronglyMeasurable t).comp_measurable measurable_snd
  have hi (t : I) : Integrable (fun z : A × Ω => W t z.2) (ν.prod μ) := by
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (hW.integrable t)).comp_measurePreserving measurePreserving_snd)
  refine ⟨ha,fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le s) (hi t) (fun _ _ _ => (hi s).integrableOn)
    (fun D hD _ => ?_) (ha s).aestronglyMeasurable
  have happ : MeasurableSet D := 𝒢.le s D hD
  rw [← integral_indicator happ,← integral_indicator happ,
    integral_prod _ ((hi s).indicator happ),integral_prod _ ((hi t).indicator happ)]
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    have hDa : MeasurableSet[ℱ s] (Prod.mk a ⁻¹' D) := by
      let : MeasurableSpace Ω := ℱ s
      exact (measurable_prodMk_left (x := a)) hD
    have he (u : I) : (fun ω => D.indicator (fun z : A × Ω => W u z.2) (a,ω)) =
        (Prod.mk a ⁻¹' D).indicator (W u) := by
      funext ω
      by_cases hω : (a,ω) ∈ D
      · rw [indicator_of_mem hω,indicator_of_mem (show ω ∈ Prod.mk a ⁻¹' D from hω)]
      · rw [indicator_of_notMem hω,indicator_of_notMem (show ω ∉ Prod.mk a ⁻¹' D from hω)]
    change (∫ ω, D.indicator (fun z : A × Ω => W s z.2) (a,ω) ∂μ) =
      ∫ ω, D.indicator (fun z : A × Ω => W t z.2) (a,ω) ∂μ
    rw [he s,he t,integral_indicator (ℱ.le s _ hDa),integral_indicator (ℱ.le s _ hDa)]
    exact hW.setIntegral_eq hst hDa)

/-- A reserve whose fiber law is constant and which is independent of
its residual on each fiber is independent of the factor and residual jointly. -/
theorem independent_reserve_of_constant_fiber_law
    {A Ω G R : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [MeasurableSpace G] [MeasurableSpace R]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : A × Ω → G) (r : A × Ω → R) (γ : Measure G)
    (hmZ : Measurable Z) (hmr : Measurable r)
    (hFiber : ∀ᵐ a ∂ν, μ.map (fun ω => Z (a,ω)) = γ ∧
      IndepFun (fun ω => Z (a,ω)) (fun ω => r (a,ω)) μ) :
    (ν.prod μ).map Z = γ ∧ IndepFun Z (fun z => (z.1,r z)) (ν.prod μ) := by
  have hLaw : (ν.prod μ).map Z = γ := by
    ext S hS
    rw [Measure.map_apply hmZ hS, Measure.prod_apply (hmZ hS),
      ← show (∫⁻ _ : A, γ S ∂ν) = γ S by simp]
    apply lintegral_congr_ae
    filter_upwards [hFiber] with a ha
    have hZa := hmZ.comp (measurable_prodMk_left (x := a))
    exact (Measure.map_apply hZa hS).symm.trans (congrArg (fun m : Measure G => m S) ha.1)
  let R' := fun z : A × Ω => (z.1,r z)
  have hmR : Measurable R' := measurable_fst.prodMk hmr
  refine ⟨hLaw,?_⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  rw [Measure.prod_apply ((hmZ hS).inter (hmR hT)),Measure.prod_apply (hmR hT),
    ← Measure.map_apply hmZ hS,hLaw,← lintegral_const_mul _]
  · apply lintegral_congr_ae
    filter_upwards [hFiber] with a ha
    let T' := Prod.mk a ⁻¹' T
    have hT' : MeasurableSet T' := measurable_prodMk_left hT
    have hZa : Measurable (fun ω => Z (a,ω)) := hmZ.comp measurable_prodMk_left
    have he := (indepFun_iff_measure_inter_preimage_eq_mul.mp ha.2) S T' hS hT'
    change μ ((fun ω => Z (a,ω)) ⁻¹' S ∩ (fun ω => r (a,ω)) ⁻¹' T') =
      γ S * μ ((fun ω => r (a,ω)) ⁻¹' T')
    rw [he,← Measure.map_apply hZa hS,ha.1]
  · exact measurable_measure_prodMk_left (hmR hT)

end DufetelleMath.Probability
