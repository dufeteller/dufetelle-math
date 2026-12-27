/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeEntropyTime
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The regularized logarithmic function used in the energy chain rule
for Lemma 15.14. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- The extension of the reciprocal regularization is constant for
negative arguments and matches the curvature at zero. -/
def energyEntropyCurvature (ε u : ℝ) : ℝ := (max u 0+ε)⁻¹

/-- The derivative of the regularized entropy on the real line. -/
def energyEntropyLog (ε u : ℝ) : ℝ :=
  Real.log ε+∫ s in 0..u, energyEntropyCurvature ε s

/-- The globally twice continuously differentiable regularization. -/
def energyEntropyBeta (ε u : ℝ) : ℝ :=
  ε*Real.log ε-ε+∫ s in 0..u, energyEntropyLog ε s

theorem energyEntropyCurvature_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (energyEntropyCurvature ε) := by
  exact ((continuous_id.max continuous_const).add continuous_const).inv₀
    (fun u => (add_pos_of_nonneg_of_pos (le_max_right u 0) hε).ne')

theorem energyEntropyCurvature_mem_Icc {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    energyEntropyCurvature ε u ∈ Icc 0 ε⁻¹ :=
  ⟨inv_nonneg.mpr (add_nonneg (le_max_right _ _) hε.le),
    inv_anti₀ hε (le_add_of_nonneg_left (le_max_right _ _))⟩

theorem energyEntropyLog_hasDerivAt {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (energyEntropyLog ε) (energyEntropyCurvature ε u) u := by
  have hc := energyEntropyCurvature_continuous hε
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem energyEntropyLog_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (energyEntropyLog ε) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u => (energyEntropyLog_hasDerivAt hε u).differentiableAt,?_⟩
  rw [funext (fun u => (energyEntropyLog_hasDerivAt hε u).deriv)]
  exact energyEntropyCurvature_continuous hε

theorem energyEntropyBeta_hasDerivAt {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (energyEntropyBeta ε) (energyEntropyLog ε u) u := by
  have hc := (energyEntropyLog_contDiff hε).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem energyEntropyBeta_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (energyEntropyBeta ε) := by
  change ContDiff ℝ (1+1) (energyEntropyBeta ε)
  refine contDiff_succ_iff_deriv.mpr ⟨fun u => (energyEntropyBeta_hasDerivAt hε u).differentiableAt,by simp,?_⟩
  rw [funext (fun u => (energyEntropyBeta_hasDerivAt hε u).deriv)]
  exact energyEntropyLog_contDiff hε

/-- On the nonnegative axis the regularized logarithm is the book's
logarithm of the shifted density. -/
theorem energyEntropyLog_of_nonnegative {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    energyEntropyLog ε u=Real.log (u+ε) := by
  have d (s : ℝ) (hs : s ∈ Icc 0 u) :
      HasDerivAt (fun x => Real.log (x+ε)) ((s+ε)⁻¹) s :=
    ((hasDerivAt_id s).add_const ε).log (add_pos_of_nonneg_of_pos hs.1 hε).ne' |>.congr_deriv (by
      simp only [id_eq,div_eq_mul_inv,one_mul])
  have he : (∫ s in 0..u, energyEntropyCurvature ε s) =
      ∫ s in 0..u, (s+ε)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    simp [energyEntropyCurvature,max_eq_left hs.1]
  have hi := (energyEntropyCurvature_continuous hε).intervalIntegrable (μ := volume) 0 u
  have h' : IntervalIntegrable (fun s => (s+ε)⁻¹) volume 0 u := hi.congr (by
    intro s hs
    have hs' := uIoc_subset_uIcc hs
    rw [uIcc_of_le hu] at hs'
    simp [energyEntropyCurvature,max_eq_left hs'.1])
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
      (fun s hs => (add_pos_of_nonneg_of_pos hs.1 hε).ne'))
    (fun s hs => d s (Ioo_subset_Icc_self hs)) h'
  rw [energyEntropyLog,he,hd]
  simp [Function.comp_apply,Pi.add_apply]

/-- The extension agrees on nonnegative values with the regularization
in (15.44). -/
theorem energyEntropyBeta_of_nonnegative {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    energyEntropyBeta ε u=(u+ε)*Real.log (u+ε)-(u+ε) := by
  let f := fun s => (s+ε)*Real.log (s+ε)-(s+ε)
  have hDf (s : ℝ) (hs : s ∈ Icc 0 u) : HasDerivAt f (energyEntropyLog ε s) s := by
    have hpos := add_pos_of_nonneg_of_pos hs.1 hε
    have h := (hasDerivAt_id s).add_const ε
    refine ((h.mul (h.log hpos.ne')).sub h).congr_deriv ?_
    have he := energyEntropyLog_of_nonnegative hε hs.1
    rw [he]
    dsimp only [id_eq]
    field_simp [hpos.ne']
    ring
  have hf : ContinuousOn f (Icc 0 u) :=
    (((Real.continuous_mul_log.comp (continuous_id.add continuous_const))).sub
      (continuous_id.add continuous_const)).continuousOn
  have hi := (energyEntropyLog_contDiff hε).continuous.intervalIntegrable (μ := volume) 0 u
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hf
    (fun s hs => hDf s (Ioo_subset_Icc_self hs)) hi
  rw [energyEntropyBeta,he]
  simp [f]

/-- The tangent estimate for the logarithm gives both a lower bound
and a uniform quadratic bound for the regularized entropy. -/
theorem energyEntropyBeta_bounds {ε u : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hu : 0 ≤ u) :
    -1≤energyEntropyBeta ε u ∧ |energyEntropyBeta ε u|≤3+2*u^2 := by
  rw [energyEntropyBeta_of_nonnegative hε hu]
  let s := u+ε
  have hs : 0 < s := add_pos_of_nonneg_of_pos hu hε
  have hk := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hk
  have hz := mul_le_mul_of_nonneg_left hk hs.le
  have h₁ : -1≤s*Real.log s-s := by
    rw [mul_sub,mul_inv_cancel₀ hs.ne',mul_one] at hz
    linarith
  have hp := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs) hs.le
  have h₂ : s*Real.log s-s≤s^2 := by nlinarith
  have hsq : s^2≤2*u^2+2 := by
    have he := mul_nonneg (sub_nonneg.mpr hε₁) (by linarith [hε] : 0 ≤ 1+ε)
    dsimp [s]
    nlinarith [sq_nonneg (u-ε)]
  exact ⟨h₁,abs_le.mpr ⟨by linarith [sq_nonneg u],by linarith⟩⟩

/-- At every nonnegative density value, the regularized entropy converges
to the continuous zero-density convention. -/
theorem energyEntropyBeta_tendsto_zero {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun ε => energyEntropyBeta ε u) (𝓝[>] 0) (𝓝 (u*Real.log u-u)) := by
  have hC : Continuous (fun ε : ℝ => (u+ε)*Real.log (u+ε)-(u+ε)) :=
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      (continuous_const.add continuous_id)
  have he : (fun ε : ℝ => (u+ε)*Real.log (u+ε)-(u+ε)) =ᶠ[𝓝[>] 0]
      (fun ε => energyEntropyBeta ε u) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (energyEntropyBeta_of_nonnegative hε hu).symm
  have ht := (hC.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [add_zero] using ht.congr' he

/-- Removal of the entropy regularization at an (L^2) time slice,
including the convention at density zero. -/
theorem tendsto_integral_energyEntropyBeta {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (p : X → ℝ) (hp : MemLp p 2 μ) (hn : 0 ≤ᵐ[μ] p) :
    Tendsto (fun ε => ∫ z, energyEntropyBeta ε (p z) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, p z*Real.log (p z)-p z ∂μ)) := by
  have hpε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  have hbε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε≤1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioc 0 1 := hpε.and hbε
  apply tendsto_integral_filter_of_dominated_convergence (fun z => 3+2*(p z)^2)
  · filter_upwards [he] with ε hε
    exact (energyEntropyBeta_contDiff hε.1).continuous.comp_aestronglyMeasurable hp.aestronglyMeasurable
  · filter_upwards [he] with ε hε
    exact hn.mono (fun _ h => by
      rw [Real.norm_eq_abs]
      exact (energyEntropyBeta_bounds hε.1 hε.2 h).2)
  · exact (integrable_const 3).add (hp.integrable_sq.const_mul 2)
  · exact hn.mono (fun _ h => energyEntropyBeta_tendsto_zero h)

/-- The regularized density ratio converges under the integral for all
integrable dissipation and drift terms vanishing on the zero set. -/
theorem tendsto_integral_energyEntropy_ratio {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p F : X → ℝ) (hp : AEMeasurable p μ) (hn : 0 ≤ᵐ[μ] p)
    (iF : Integrable F μ) (hz : ∀ᵐ z ∂μ, p z=0 → F z=0) :
    Tendsto (fun ε => ∫ z, p z/(p z+ε)*F z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, F z ∂μ)) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
  · exact Eventually.of_forall (fun ε =>
      (hp.div (hp.add aemeasurable_const)).aestronglyMeasurable.mul iF.aestronglyMeasurable)
  · filter_upwards [hε] with ε hε
    refine hn.mono (fun z hz => ?_)
    have hpos : 0<p z+ε := add_pos_of_nonneg_of_pos hz hε
    have hh : 0≤p z/(p z+ε) := div_nonneg hz hpos.le
    rw [norm_mul,Real.norm_of_nonneg hh]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_iff₀ hpos).2 (by linarith))
  · exact iF.norm
  · filter_upwards [hn,hz] with z hn hz
    by_cases h : p z=0
    · simp [h,hz h]
    have h' : (fun ε : ℝ => p z/(p z+ε)*F z) 0=F z := by simp [h]
    have hc : ContinuousAt (fun ε : ℝ => p z/(p z+ε)*F z) 0 :=
      (continuousAt_const.div (continuous_const.add continuous_id).continuousAt
        (by simpa only [Pi.add_apply,id_eq,add_zero] using h)).mul continuousAt_const
    simpa only [h'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

/-- The unregularized entropy integrand is integrable on each finite
cell on which the density is in (L^2). -/
theorem integrable_energyEntropy_density_log {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (p : X → ℝ) (hp : MemLp p 2 μ) (hn : 0 ≤ᵐ[μ] p) :
    Integrable (fun z => p z*Real.log (p z)) μ := by
  have ib : Integrable (fun z => 3+2*(p z)^2) μ :=
    (integrable_const 3).add (hp.integrable_sq.const_mul 2)
  have ih : Integrable (fun z => p z*Real.log (p z)-p z) μ := by
    apply ib.mono' ((Real.continuous_mul_log.sub continuous_id).comp_aestronglyMeasurable
      hp.aestronglyMeasurable)
    filter_upwards [hn] with z hz
    change 0 ≤ p z at hz
    rw [Real.norm_eq_abs]
    have hn' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioc 0 1 := by
      exact (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))
    exact le_of_tendsto ((energyEntropyBeta_tendsto_zero hz).abs)
      (hn'.mono (fun ε hε => (energyEntropyBeta_bounds hε.1 hε.2 hz).2))
  have hs := ih.add (hp.integrable (by norm_num))
  apply hs.congr
  exact ae_of_all _ (fun z => sub_add_cancel _ _)

end LSV
