/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoIntegrandCongruence
import Foundations.Probability.RelativeCompletion

/-! replacing a completed coefficient by the original coefficient
on a full-measure set of paths. Unlike the pre-existing time-section
congruence, this uses relative completion to preserve adaptedness of the
new stopped compensators. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV.OriginalLSVCoefficientValues
noncomputable section

/-- The actual L² completion depends only on the integrand in its bracket
energy measure. The time-section equality need only hold on a full set
of paths. -/
theorem IsFiniteBracketEnergyItoIntegral.congr_integrand_path_ae
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {θ F G : ℝ → Ω → ℝ}
    {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (h : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J)
    (hG : Measurable (fun w : ℝ × Ω => G w.1 w.2))
    (he : ∀ᵐ u ∂μ, (fun s => F s u) =ᵐ[volume.restrict (Ioc 0 d.T)] (fun s => G s u)) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ G J := by
  have hp : (fun w : Ω × ℝ => F w.2 w.1) =ᵐ[μ.prod (volume.restrict (Ioc 0 d.T))]
      (fun w => G w.2 w.1) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h.integrand_measurable.comp measurable_swap) (hG.comp measurable_swap))).mpr he
  have hw : (fun w : Ω × ℝ => F w.2 w.1) =ᵐ[d.bracketEnergyMeasure μ θ]
      (fun w => G w.2 w.1) := (withDensity_absolutelyContinuous _ _).ae_eq hp
  obtain ⟨Fn,Jn,hJn,hJa,hE,hI⟩ := h.approximation
  refine ⟨hG,h.integrand_memLp.ae_eq hw,h.integral_memLp,Fn,Jn,hJn,hJa,?_,hI⟩
  have heq (n : ℕ) : (∫ w,(Fn n w.2 w.1-G w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) =
      ∫ w,(Fn n w.2 w.1-F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ :=
    integral_congr_ae (hw.mono (fun _ hw' => by dsimp only at hw' ⊢; rw [hw']))
  simpa only [heq] using hE

/-- The stopped compensators are equal a.s., not necessarily everywhere.
Their measurability and relative completion yield adaptedness of the new
versions; the martingale congruence is then legitimate. -/
theorem IsContinuousLocalUnitClockItoIntegral.congr_integrand_path_ae
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (h : d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F J)
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (hG : Measurable (fun w : ℝ × Ω => G w.1 w.2))
    (he : ∀ᵐ u ∂μ, (fun s => F s u) =ᵐ[volume.restrict (Ioc 0 d.T)] (fun s => G s u)) :
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W G J := by
  obtain ⟨σ,hσ,hmono,hend,hJ⟩ := h
  refine ⟨σ,hσ,hmono,hend,hJ.measurable_integral,hJ.integral_adapted,hJ.integral_martingale,
    fun n => (hJ.integral_property n).congr_integrand_path_ae hG he,?_⟩
  intro n
  let θ := d.stoppedBracketDensity (fun _ _ => (1 : ℝ)) (σ n)
  let R := fun (t : Icc (0 : ℝ) d.T) u => (J u (min t (σ n u)))^2 -
    ∫ s in Ioc 0 t.1,(G s u)^2*θ s u
  have hθ : Measurable (fun w : ℝ × Ω => θ w.1 w.2) :=
    d.stoppedBracketDensity_measurable _ measurable_const _ (d.finite_stoppingTime_measurable ℱ _ (hσ n))
  have hm (t : Icc (0 : ℝ) d.T) : Measurable (R t) :=
    (((hJ.integral_martingale n).stronglyAdapted t).mono (ℱ.le t)).measurable.pow_const 2 |>.sub
      (((hG.pow_const 2).mul hθ).stronglyMeasurable.integral_prod_left').measurable
  have hEq (t : Icc (0 : ℝ) d.T) :
      (fun u => (J u (min t (σ n u)))^2 - ∫ s in Ioc 0 t.1,(F s u)^2*θ s u) =ᵐ[μ] R t := by
    filter_upwards [he] with u hu
    have hi : (∫ s in Ioc 0 t.1,(F s u)^2*θ s u) = ∫ s in Ioc 0 t.1,(G s u)^2*θ s u := by
      apply integral_congr_ae
      exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl t.2.2) hu).mono
        (fun _ hs => by dsimp only at hs ⊢; rw [hs])
    dsimp only [R]
    rw [hi]
  have hRa : StronglyAdapted ℱ R := by
    have hh := stronglyAdapted_relativeCompleted_of_ae μ ℱ R hm
      (fun t => ((hJ.integral_compensator n).stronglyAdapted t).aestronglyMeasurable.congr (hEq t))
    rwa [hcomplete] at hh
  exact (hJ.integral_compensator n).congr hRa hEq

end
end LSV.OriginalLSVCoefficientValues
