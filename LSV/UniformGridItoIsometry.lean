/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.UniformGridItoIntegral
import LSV.UniformStepPrefixEnergy
import Foundations.MeasureTheory.MeanSquare

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem integral_square_tendsto_of_L2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n,MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (he : Tendsto (fun n => ∫ ω,(X n ω-Y ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω,(X n ω)^2 ∂μ) atTop (𝓝 (∫ ω,(Y ω)^2 ∂μ)) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    tendsto_integral_norm_sq_of_integral_norm_sub_sq hX hY
      (by simpa only [Real.norm_eq_abs, sq_abs] using he)

/-- Convergence of time-law energies on every prefix of the horizon. -/
theorem bounded_time_law_energy_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0≤T)
    (X : ℕ → ℝ → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (hX : ∀ n,Measurable (fun p : ℝ × Ω => X n p.1 p.2))
    (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (C : ℕ → ℝ) (D : ℝ) (hbX : ∀ n s ω,|X n s ω|≤C n) (hbF : ∀ s ω,|F s ω|≤D)
    (he : Tendsto (fun n => ∫ ω,(∫ s in Ioc 0 T,(X n s ω-F s ω)^2) ∂μ) atTop (𝓝 0))
    (t : ℝ) (ht : 0≤t) (htT : t≤T) :
    Tendsto (fun n => ∫ ω,(∫ s in Ioc 0 t,(X n s ω)^2) ∂μ) atTop
      (𝓝 (∫ ω,(∫ s in Ioc 0 t,(F s ω)^2) ∂μ)) := by
  have hb (n s ω) : |X n s ω-F s ω|≤C n+D :=
    (abs_sub _ _).trans (add_le_add (hbX n s ω) (hbF s ω))
  have hl (n) : (∫ ω,(∫ s in Ioc 0 t,(X n s ω-F s ω)^2) ∂μ)≤
      ∫ ω,(∫ s in Ioc 0 T,(X n s ω-F s ω)^2) ∂μ := by
    apply integral_mono
      (bounded_time_law_square_integrable μ t ht _ ((hX n).sub hF) (C n+D) (hb n))
      (bounded_time_law_square_integrable μ T hT _ ((hX n).sub hF) (C n+D) (hb n))
    intro ω
    apply setIntegral_mono_set (bounded_time_square_integrable T _ ((hX n).sub hF) (C n+D) (hb n) ω)
      (ae_of_all _ (fun _ => sq_nonneg _))
    exact ae_of_all _ (fun s hs => ⟨hs.1,hs.2.trans htT⟩)
  have hep := squeeze_zero (fun n => integral_nonneg (fun ω => integral_nonneg (fun s => sq_nonneg _))) hl he
  let ν := μ.prod (volume.restrict (Ioc 0 t))
  have hXm (n) : MemLp (fun p : Ω × ℝ => X n p.2 p.1) 2 ν := by
    apply (memLp_const (C n)).mono' ((hX n).comp measurable_swap).aestronglyMeasurable
    exact ae_of_all _ (fun p => hbX n p.2 p.1)
  have hFm : MemLp (fun p : Ω × ℝ => F p.2 p.1) 2 ν := by
    apply (memLp_const D).mono' (hF.comp measurable_swap).aestronglyMeasurable
    exact ae_of_all _ (fun p => hbF p.2 p.1)
  have hep' : Tendsto (fun n => ∫ p : Ω × ℝ,(X n p.2 p.1-F p.2 p.1)^2 ∂ν) atTop (𝓝 0) := by
    have heq (n) : (∫ p : Ω × ℝ,(X n p.2 p.1-F p.2 p.1)^2 ∂ν)=
        ∫ ω,(∫ s in Ioc 0 t,(X n s ω-F s ω)^2) ∂μ :=
      integral_prod _ ((hXm n).sub hFm).integrable_sq
    simpa only [heq] using hep
  have hlim := integral_square_tendsto_of_L2 ν _ _ hXm hFm hep'
  have heX (n) : (∫ p : Ω × ℝ,(X n p.2 p.1)^2 ∂ν)=
      ∫ ω,(∫ s in Ioc 0 t,(X n s ω)^2) ∂μ := integral_prod _ (hXm n).integrable_sq
  have heF : (∫ p : Ω × ℝ,(F p.2 p.1)^2 ∂ν)=
      ∫ ω,(∫ s in Ioc 0 t,(F s ω)^2) ∂μ := integral_prod _ hFm.integrable_sq
  simpa only [heX,heF] using hlim

namespace OriginalLSVCoefficientValues

/-- Itô isometry for the completed integral, on EVERY [0,t]. In particular
the completion is an isometry, not just a designation of a chosen limit. -/
theorem IsUniformGridItoIntegral.isometry
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(J t ω)^2 ∂μ)=∫ ω,(∫ s in Ioc 0 t.1,(F s ω)^2) ∂μ := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  obtain ⟨D,hD⟩ := hJ.integrand_bounded
  let X := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1) t
  have hX (n) : MemLp (X n) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _ => hHb n k) t
  have hj := integral_square_tendsto_of_L2 μ X (J t) hX (hJ.integral_memLp t) (hHl t)
  have he (n) : (∫ ω,(X n ω)^2 ∂μ)=
      ∫ ω,(∫ s in Ioc 0 t.1,(d.uniformStepField n (H n) s ω)^2) ∂μ :=
    d.uniformStepProcess_isometry hT μ ℱ W hW hQ hW2 n (H n) (hHa n) (C n) (hC n) (hHb n) t
  simp_rw [he] at hj
  exact tendsto_nhds_unique hj (bounded_time_law_energy_tendsto μ d.T hT.le _ F
    (fun n => d.uniformStepField_measurable n (H n) (fun k => ((hHa n k).mono (ℱ.le _)).measurable))
    hJ.integrand_measurable C D (fun n _ => hHb n _) hD hHe t.1 t.2.1 t.2.2)

/-- The unit-clock martingale identity supplies the square integrability
of the driver, so the isometry requires no separate moment hypothesis. -/
theorem IsUniformGridItoIntegral.isometry_of_unit_clock
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (t : Icc (0 : ℝ) d.T) :
    (∫ ω,(J t ω)^2 ∂μ)=∫ ω,(∫ s in Ioc 0 t.1,(F s ω)^2) ∂μ := by
  have hW2 (u) : MemLp (W u) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hW.integrable u).aestronglyMeasurable).2
    have he : (fun ω => W u ω ^ 2) =
        (fun ω => W u ω ^ 2 - u.1) + (fun _ => u.1) := by
      funext ω
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact (hQ.integrable u).add (integrable_const u.1)
  exact hJ.isometry (hT := hT) hW hQ hW2 t

end OriginalLSVCoefficientValues
end
end LSV
