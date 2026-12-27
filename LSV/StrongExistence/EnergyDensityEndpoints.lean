/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyLogarithmicTest
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Endpoint properties of the continuous real L² energy
representative, transported from the original occupation density. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

/-- The nonnegative cone of real L² is closed, so nonnegativity
throughout the closed time interval follows from the occupation class. -/
theorem continuous_energy_nonnegative_of_ae {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {T : ℝ}
    (hT : 0 < T) (U : ℝ → Lp ℝ 2 ν) (hU : ContinuousOn U (Icc 0 T))
    (h : ∀ᵐ t ∂activeTimeMeasure T, 0 ≤ᵐ[ν] U t) :
    ∀ t ∈ Icc 0 T, 0 ≤ᵐ[ν] U t := by
  let S : Set (Lp ℝ 2 ν) := Ici 0
  let d := fun t => Metric.infDist (U t) S
  have hc : ContinuousOn d (Icc 0 T) := (Metric.continuous_infDist_pt S).comp_continuousOn hU
  have hd : d =ᵐ[volume.restrict (Icc 0 T)] fun _ => 0 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact h.mono (fun _ hw => Metric.infDist_zero_of_mem ((Lp.coeFn_nonneg _).1 hw))
  have he := Measure.eqOn_Icc_of_ae_eq volume hT.ne hd hc continuousOn_const
  intro t ht
  apply (Lp.coeFn_nonneg _).2
  have hclosed : IsClosed S := isClosed_Ici
  have hn : S.Nonempty := ⟨0, by change (0 : Lp ℝ 2 ν) ≤ 0; exact le_rfl⟩
  exact (hclosed.mem_iff_infDist_zero hn).2 (he ht)

/-- Integrating real L² functions over a finite cell is continuous. -/
theorem continuous_integral_real_L2 {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsFiniteMeasure ν] :
    Continuous (fun U : Lp ℝ 2 ν => ∫ z, U z ∂ν) := by
  let o := (memLp_const (μ := ν) (p := 2) (1:ℝ)).toLp (fun _ : Z => 1)
  have e (U : Lp ℝ 2 ν) : (∫ z, U z ∂ν)=⟪o,U⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := ν) (p := 2) (1:ℝ)).coeFn_toLp] with z hz
    change o z=1 at hz
    rw [Real.inner_apply,hz,one_mul]
  simp_rw [e]
  exact (innerSL ℝ o).continuous

/-- Positivity, mass, and endpoint integrability for the physical cell
follow from continuity in the equivalent normalized L² space. -/
theorem periodic_energy_density_endpoints {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)))
    (p : ℝ × (ℝ × ℝ) → ℝ) (N : ℝ) (hU : ContinuousOn U (Icc 0 T))
    (hp : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p)
    (he : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p (t,z))
    (hN : ∀ᵐ t ∂activeTimeMeasure T, (∫ z, p (t,z) ∂rectangleMeasure Lx Ly)=N) :
    ∀ t ∈ Icc 0 T, MemLp (U t : ℝ × ℝ → ℝ) 2 (rectangleMeasure Lx Ly) ∧
      (0 ≤ᵐ[rectangleMeasure Lx Ly] U t) ∧ (∫ z, U t z ∂rectangleMeasure Lx Ly)=N := by
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let c := ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcf : c ≠ (∞ : ℝ≥0∞) := by dsimp [c]; finiteness
  have hν : ν = c • rectangleMeasure Lx Ly := normalized_rectangle_measure Lx Ly
  haveI (L : ℝ) : IsFiniteMeasure (cellMeasure L) := ⟨by simp [cellMeasure,Measure.smul_apply]; finiteness⟩
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have i (t : ℝ) : MemLp (U t : ℝ × ℝ → ℝ) 2 (rectangleMeasure Lx Ly) := by
    have H := Lp.memLp (U t)
    change MemLp (U t : ℝ × ℝ → ℝ) 2 ν at H
    rw [hν] at H
    have H' := H.smul_measure (c := c⁻¹) (by simp [hc])
    rw [smul_smul,ENNReal.inv_mul_cancel hc hcf,one_smul] at H'
    exact H'
  have hn : ∀ᵐ t ∂activeTimeMeasure T, 0 ≤ᵐ[ν] U t := by
    filter_upwards [he,Measure.ae_ae_of_ae_prod hp] with t ht ht'
    rw [hν]
    exact Measure.ae_smul_measure ((ht.and ht').mono (fun z hz => by
      change 0 ≤ U t z
      rw [hz.1]
      exact hz.2)) _
  let M := fun t => ∫ z, U t z ∂ν
  have hM : ContinuousOn M (Icc 0 T) := continuous_integral_real_L2.comp_continuousOn hU
  have hscale (f : ℝ × ℝ → ℝ) : (∫ z, f z ∂ν)=c.toReal*(∫ z, f z ∂rectangleMeasure Lx Ly) := by
    rw [hν,integral_smul_measure,smul_eq_mul]
  have hm : M =ᵐ[volume.restrict (Icc 0 T)] fun _ => c.toReal*N := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [he,hN] with t ht hmt
    change (∫ z, U t z ∂ν)=_
    rw [hscale,integral_congr_ae ht,hmt]
  have eM := Measure.eqOn_Icc_of_ae_eq volume hT.ne hm hM continuousOn_const
  intro t ht
  refine ⟨i t,?_,?_⟩
  · have hh := continuous_energy_nonnegative_of_ae hT U hU hn t ht
    change ∀ᵐ z ∂ν, 0≤U t z at hh
    rwa [hν,Measure.ae_ennreal_smul_measure_iff hc] at hh
  · have e := eM ht
    change (∫ z, U t z ∂ν)=c.toReal*N at e
    rw [hscale] at e
    exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hc,hcf⟩) e

end LSV
