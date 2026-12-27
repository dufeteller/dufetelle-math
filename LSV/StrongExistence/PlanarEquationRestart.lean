/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.LocalItoRestart
import LSV.PlanarPathCoefficientIntegral
import LSV.StrongExistence.SpecifiedFactorFirstLaw

/-! Deterministic restriction of an actual weak planar equation. The
initial state of the restarted equation is the original state at the
restart time, including the dependence between its two coordinates. -/

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

namespace LSV

/-- Restrict a state path to the translated interval, retaining its
value at the new initial time. -/
def restartPlanarPath {T r : ℝ} (hr : 0 ≤ r) (X : VectorPath T) : VectorPath (T-r) :=
  ⟨X ∘ restartTime hr,X.continuous.comp (continuous_restartTime hr)⟩

theorem scalarTimeClamp_restart {T r s : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (hs : s ∈ Icc 0 (T-r)) :
    restartTime hr (scalarTimeClamp (T-r) (sub_nonneg.mpr hrT) s) =
      scalarTimeClamp T (hr.trans hrT) (r+s) := by
  apply Subtype.ext
  change r+(scalarTimeClamp (T-r) (sub_nonneg.mpr hrT) s).val =
    (scalarTimeClamp T (hr.trans hrT) (r+s)).val
  rw [scalarTimeClamp_value _ _ _ hs,scalarTimeClamp_value _ _ _
    ⟨add_nonneg hr hs.1,by linarith [hs.2]⟩]

theorem restart_planar_coefficient_integral {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (X : VectorPath T) (b : ℝ × (ℝ × ℝ) → ℝ)
    (hb : IntegrableOn (fun s => b (s,X (scalarTimeClamp T (hr.trans hrT) s))) (Ioc 0 T))
    (t : Icc (0 : ℝ) (T-r)) :
    planarPathCoefficientIntegral b T (hr.trans hrT) (r+t.val) X -
      planarPathCoefficientIntegral b T (hr.trans hrT) r X =
    planarPathCoefficientIntegral (fun z => b (r+z.1,z.2)) (T-r)
      (sub_nonneg.mpr hrT) t.val (restartPlanarPath hr X) := by
  rw [planarPathCoefficientIntegral,planarPathCoefficientIntegral,
    restart_setIntegral_sub hr t.2 _ hb,planarPathCoefficientIntegral]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change b (r+s,X (scalarTimeClamp T (hr.trans hrT) (r+s))) =
    b (r+s,X (restartTime hr (scalarTimeClamp (T-r) (sub_nonneg.mpr hrT) s)))
  rw [scalarTimeClamp_restart hr hrT (Ioc_subset_Icc_self (Ioc_subset_Ioc_right t.2.2 hs))]

theorem restart_planar_coefficient_integrable {T r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (X : VectorPath T) (b : ℝ × (ℝ × ℝ) → ℝ)
    (hb : IntegrableOn (fun s => b (s,X (scalarTimeClamp T (hr.trans hrT) s))) (Ioc 0 T)) :
    IntegrableOn (fun s => b (r+s,restartPlanarPath hr X
      (scalarTimeClamp (T-r) (sub_nonneg.mpr hrT) s))) (Ioc 0 (T-r)) := by
  have H := (restart_time_measurePreserving T r).integrable_comp_of_integrable
    (hb.mono_set (Ioc_subset_Ioc hr le_rfl))
  apply H.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  change b (r+s,X (scalarTimeClamp T (hr.trans hrT) (r+s))) =
    b (r+s,X (restartTime hr (scalarTimeClamp (T-r) (sub_nonneg.mpr hrT) s)))
  rw [scalarTimeClamp_restart hr hrT (Ioc_subset_Icc_self hs)]

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

theorem restart_planar_coordinate_equation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (δ : ℝ) (hδ : 0 ≤ δ) (hδT : δ < d.T)
    (X : Ω → VectorPath d.T) (J : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (coord : ℝ × ℝ → ℝ) (b : ℝ × (ℝ × ℝ) → ℝ)
    (hb : ∀ᵐ w ∂μ, IntegrableOn (fun s => b (s,X w (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T))
    (heq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      coord (X w t) = coord (X w ⟨0,le_rfl,hT.le⟩) +
        planarPathCoefficientIntegral b d.T hT.le t.val (X w) + J w t) :
    let X' := restartPlanarPath hδ ∘ X
    let J' := restartIntegralPath hδ hδT.le ∘ J
    ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) (d.T-δ),
      coord (X' w t) = coord (X' w ⟨0,le_rfl,sub_nonneg.mpr hδT.le⟩) +
        planarPathCoefficientIntegral (fun z => b (δ+z.1,z.2)) (d.T-δ)
          (sub_nonneg.mpr hδT.le) t.val (X' w) + J' w t := by
  intro X' J'
  filter_upwards [hb,heq] with w hb heq t
  have h := restart_planar_coefficient_integral hδ hδT.le (X w) b hb t
  have ht := heq (restartTime hδ t)
  have h₀ := heq ⟨δ,hδ,hδT.le⟩
  have he : restartTime hδ ⟨0,le_rfl,sub_nonneg.mpr hδT.le⟩ = ⟨δ,hδ,hδT.le⟩ :=
    Subtype.ext (add_zero _)
  change coord (X w (restartTime hδ t)) =
    coord (X w (restartTime hδ ⟨0,le_rfl,sub_nonneg.mpr hδT.le⟩)) +
      planarPathCoefficientIntegral (fun z => b (δ+z.1,z.2)) (d.T-δ)
        (sub_nonneg.mpr hδT.le) t.val (restartPlanarPath hδ (X w)) +
      (J w (restartTime hδ t) - J w ⟨δ,hδ,hδT.le⟩)
  rw [he,← h,ht,h₀]
  simp only [restartTime]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The restarted Brownian pair retains the translated correlation along
the same state path and the original past at the restart time. -/
theorem restart_correlated_brownian_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδT : δ < d.T)
    (A B : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ A)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B)
    (ρ : Icc (0 : ℝ) d.T → Ω → ℝ) (hρ : IsStronglyProgressive ℱ ρ)
    (R : ℝ) (hR : ∀ t w, |ρ t w| ≤ R)
    (hAB : Martingale (fun t w => A t w*B t w -
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t w) ℱ μ) :
    let e := d.scalarRestart δ ⟨hδ,hδT.le⟩
    let ℱ' := restartFiltration hδ (relativeCompletedFiltration μ ℱ)
    let A' := restartDisplacement hδ hδT.le A
    let B' := restartDisplacement hδ hδT.le B
    FiniteHorizonBrownian e.T (sub_nonneg.mpr hδT.le) μ ℱ' A' ∧
    FiniteHorizonBrownian e.T (sub_nonneg.mpr hδT.le) μ ℱ' B' ∧
    Martingale (fun t w => A' t w*B' t w -
      e.bracketDensityPrimitive
        (e.progressiveRealExtension (sub_nonneg.mpr hδT.le) (ρ ∘ restartTime hδ)) t w) ℱ' μ := by
  intro e ℱ' A' B'
  let ℱc := relativeCompletedFiltration μ ℱ
  let hcc := relativeCompletedFiltration_idempotent μ ℱ
  let ρ₀ := d.progressiveRealExtension hT.le ρ
  let ρ' := e.progressiveRealExtension (sub_nonneg.mpr hδT.le) (ρ ∘ restartTime hδ)
  have hρc : IsStronglyProgressive ℱc ρ := fun t =>
    (hρ t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hρm := d.progressiveRealExtension_measurable hT.le ℱ ρ hρ
  have hρ'm := e.progressiveRealExtension_measurable (sub_nonneg.mpr hδT.le) ℱ' (ρ ∘ restartTime hδ)
    (LSV.IsStronglyProgressive.restartTime hδ hρc)
  have hi : Integrable (fun z : Ω × ℝ => ρ₀ z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    refine Integrable.mono' (integrable_const R) (hρm.comp measurable_swap).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by
      simpa [ρ₀,progressiveRealExtension,Real.norm_eq_abs] using
        hR (scalarTimeClamp d.T hT.le z.2) z.1)
  have he : ∀ᵐ w ∂μ, ∀ᵐ t ∂volume.restrict (Ioc 0 (d.T-δ)), ρ₀ (δ+t) w = ρ' t w :=
    ae_of_all _ (fun w => (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => by
      change ρ (scalarTimeClamp d.T hT.le (δ+t)) w =
        ρ (restartTime hδ (scalarTimeClamp (d.T-δ) (sub_nonneg.mpr hδT.le) t)) w
      rw [scalarTimeClamp_restart hδ hδT.le (Ioc_subset_Icc_self ht)]))
  have hAc := hA.relativeCompleted
  have hBc := hB.relativeCompleted
  have hABc := martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hAB
  refine ⟨DufetelleMath.StochasticCalculus.brownian_restart hδ hδT.le hAc,
    DufetelleMath.StochasticCalculus.brownian_restart hδ hδT.le hBc,?_⟩
  exact martingale_restart_mixed_density hδ hδT.le hcc hAc.martingale hBc.martingale
    hAc.memLp_two hBc.memLp_two ρ₀ ρ' (hρ'm.comp measurable_swap) hi he hABc

end OriginalLSVCoefficientValues
end LSV
