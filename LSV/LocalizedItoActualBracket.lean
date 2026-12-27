/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoCrossCompensator
import LSV.RelativeCompletedFiltration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Relative augmentation by ambient null sets preserves all martingale
identities. It is explicitly constructed; completeness is not imposed as a
new assumption on the initial probability space. -/
theorem martingale_relativeCompleted {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) :
    Martingale X (relativeCompletedFiltration μ ℱ) μ := by
  exact martingale_relativeCompleted_of_isFiniteMeasure μ ℱ X hX

/-- The actual cumulative energy of a finite-energy integrand is continuous
and increasing along almost every path. This conclusion concerns the raw
integral, simultaneously at all times. -/
theorem timeLaw_energy_primitive_continuous_monotone
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (T : ℝ) (hT : 0≤T) (F : ℝ → Ω → ℝ)
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T)))) :
    ∀ᵐω ∂μ,Continuous (fun t : Icc (0:ℝ) T=>∫s in Ioc 0 t.1,(F s ω)^2) ∧
      Monotone (fun t : Icc (0:ℝ) T=>∫s in Ioc 0 t.1,(F s ω)^2) := by
  filter_upwards [hF.integrable_sq.prod_right_ae] with ω hω
  have hi : IntervalIntegrable (fun s=>(F s ω)^2) volume 0 T:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hω
  have hc : ContinuousOn (fun t=>∫s in 0..t,(F s ω)^2) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hi (a:=0) left_mem_uIcc
  constructor
  · have hcr:=hc.comp_continuous continuous_subtype_val (fun t=>t.2)
    convert hcr using 1
    funext t
    exact (intervalIntegral.integral_of_le t.2.1).symm
  · intro s t hst
    apply setIntegral_mono_set
      (hω.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl)) (ae_of_all _ (fun _=>sq_nonneg _))
    exact ae_of_all _ (fun r hr=>⟨hr.1,hr.2.trans hst⟩)

namespace OriginalLSVCoefficientValues

/-- The raw cumulative energy, with its genuine continuous increasing
paths, satisfies the quadratic martingale identity after the explicitly
constructed relative augmentation. No adaptation hypothesis on that energy
is added. -/
theorem IsFiniteEnergyItoIntegral.actual_square_compensator
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJa : StronglyAdapted ℱ J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    StronglyAdapted (relativeCompletedFiltration μ ℱ)
      (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2) ∧
    Martingale (fun t ω=>(J t ω)^2-(∫s in Ioc 0 t.1,(F s ω)^2))
      (relativeCompletedFiltration μ ℱ) μ ∧
    (∀ᵐω ∂μ,Continuous (fun t : Icc (0:ℝ) d.T=>∫s in Ioc 0 t.1,(F s ω)^2) ∧
      Monotone (fun t : Icc (0:ℝ) d.T=>∫s in Ioc 0 t.1,(F s ω)^2)) := by
  obtain ⟨A,hAa,hAi,hAe,hAM⟩:=hJ.exists_square_compensator (hT:=hT) hJa hW hQ hW2
  have ha:StronglyAdapted (relativeCompletedFiltration μ ℱ)
      (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _
    · intro t
      exact (hJ.integrand_measurable.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
    · intro t
      exact (hAa t).aestronglyMeasurable.congr (hAe t)
  refine ⟨ha,?_,timeLaw_energy_primitive_continuous_monotone μ d.T hT.le F hJ.integrand_memLp⟩
  apply (martingale_relativeCompleted μ ℱ _ hAM).congr
    (fun t=>((hJa t).mono (le_relativeCompletedFiltration μ ℱ t)).pow 2 |>.sub (ha t))
  intro t
  exact (hAe t).mono (fun ω h=>by change (J t ω)^2-A t ω=(J t ω)^2-_; rw [h])

/-- The raw time integral of the product of two integrands is the
cross compensator of their actual Itô integrals on the common driver,
after relative completion. -/
theorem IsFiniteEnergyItoIntegral.actual_cross_compensator
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W G K)
    (hJa : StronglyAdapted ℱ J) (hKa : StronglyAdapted ℱ K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) :
    let C := fun (t : Icc (0 : ℝ) d.T) ω => ∫ r in Ioc (0 : ℝ) t.1,F r ω*G r ω
    StronglyAdapted (relativeCompletedFiltration μ ℱ) C ∧
      Martingale (fun t ω => J t ω*K t ω-C t ω) (relativeCompletedFiltration μ ℱ) μ := by
  intro C
  obtain ⟨A,hAa,_,hAe,hAM⟩ := hJ.exists_cross_compensator (hT := hT) hK hJa hKa hW hQ hW₂
  have hCa : StronglyAdapted (relativeCompletedFiltration μ ℱ) C := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ C
    · intro t
      exact (hJ.integrand_measurable.mul hK.integrand_measurable).stronglyMeasurable.integral_prod_left'.measurable
    · intro t
      exact (hAa t).aestronglyMeasurable.congr (hAe t)
  refine ⟨hCa,(martingale_relativeCompleted μ ℱ _ hAM).congr (fun t => ?_) (fun t => ?_)⟩
  · exact (((hJa t).mono (le_relativeCompletedFiltration μ ℱ t)).mul
      ((hKa t).mono (le_relativeCompletedFiltration μ ℱ t))).sub (hCa t)
  · exact (hAe t).mono (fun ω h => by change J t ω*K t ω-A t ω = _; rw [h])

end OriginalLSVCoefficientValues
end
end LSV
