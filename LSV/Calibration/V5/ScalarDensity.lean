/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarPath
import LSV.ScalarParametrixMixtureDensity
import LSV.ScalarSmoothTestSeparation
import LSV.UniformL2MeasureDensity

/-!
# A density at every positive date without differentiating the target

The distributional Duhamel formula can be read as an identity of
measures because both the Gaussian mixture and the time integral of
the defect are integrable. In particular no prior density of Q is used.
-/

open MeasureTheory Set Real Filter
open scoped Topology NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 370000
namespace LSV.Calibration.V5
noncomputable section

private theorem density_from_smooth (μ : ProbabilityMeasure ℝ) {p : ℝ → ℝ}
    (hm : Measurable p) (hi : Integrable p)
    (he : ∀ f : ScalarSmoothCompactTest,
      (∫ y, f.1 y * p y) = ∫ y, f.1 y ∂(μ : Measure ℝ)) :
    (∀ᵐ y, 0 ≤ p y) ∧ (μ : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (p y)) := by
  apply density_of_compact_integral_identity _ _ _ hm hi.locallyIntegrable
  intro f
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  choose g hg using fun n => scalar_compact_test_smooth_approximation f (δ n)
    (by unfold δ; positivity)
  have he' (n : ℕ) : (∫ y, (g n).1 y * p y) = ∫ y, (g n).1 y ∂(μ : Measure ℝ) := he _
  have ht (x : ℝ) : Tendsto (fun n => (g n).1 x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact (hg n x).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let M := 1+‖f.toBoundedContinuousFunction‖
  have hb (n : ℕ) (x : ℝ) : ‖(g n).1 x‖ ≤ M := by
    have hh : δ n ≤ 1 := by unfold δ; rw [div_le_one (by positivity)]; simp
    exact (norm_le_norm_sub_add _ (f x)).trans (add_le_add ((hg n x).le.trans hh)
      (f.toBoundedContinuousFunction.norm_coe_le_norm _))
  have h₁ : Tendsto (fun n => ∫ y, (g n).1 y * p y) atTop (𝓝 (∫ y, f y * p y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => M*‖p y‖)
      (fun n => ((g n).1.continuous.measurable.mul hm).aestronglyMeasurable)
      (hi.norm.const_mul M) (fun n => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => (ht y).mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  have h₂ : Tendsto (fun n => ∫ y, (g n).1 y ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ y, f y ∂(μ : Measure ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (g n).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)
  simp_rw [he'] at h₁
  rw [show (fun x => p x * f x) = (fun x => f x * p x) from funext fun _ => mul_comm _ _]
  exact tendsto_nhds_unique h₁ h₂

variable {a : ℝ × ℝ → ℝ} {T lo hi : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {K : ℝ≥0}

attribute [local irreducible] scalarTerminalFrozenGaussian scalarTerminalDefect

def leading (a : ℝ × ℝ → ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (w : ℝ × ℝ) :=
  ∫ x, scalarTerminalFrozenGaussian a 0 w.1 x w.2 ∂(Q 0 : Measure ℝ)

def duhamel (a : ℝ × ℝ → ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (w : ℝ × ℝ) :=
  leading a Q w + ∫ s in Ioc 0 w.1, scalarTerminalDefectLaw Q a w.1 (s,w.2)

theorem measurable_duhamel (ha : Measurable a) (hq : Continuous Q) :
    Measurable (duhamel a Q) := by
  let U (z : (ℝ × ℝ) × ℝ) := (((0:ℝ),z.1.1),(z.2,z.1.2))
  let W (z : ((ℝ × ℝ) × ℝ) × ℝ) := ((z.1.2,z.1.1.1),(z.2,z.1.1.2))
  have hU : Measurable U := by unfold U; fun_prop
  have hW : Measurable W := by unfold W; fun_prop
  have hg := (scalarTerminalFrozenGaussian_joint_measurable a ha).comp hU
  have hh := (scalarTerminalDefect_joint_measurable a ha).comp hW
  have hv : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      scalarTerminalDefectLaw Q a z.1.1 (z.2,z.1.2)) :=
    (hh.stronglyMeasurable.integral_kernel_prod_right'
      (κ := narrowContinuousKernel (fun z : (ℝ × ℝ) × ℝ => Q z.2) (hq.comp continuous_snd))).measurable
  let S := {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ioc 0 z.1.1}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have he (w : ℝ × ℝ) : duhamel a Q w = leading a Q w +
      ∫ s, S.indicator (fun z => scalarTerminalDefectLaw Q a z.1.1 (z.2,z.1.2)) (w,s) := by
    unfold duhamel
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [funext he]
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := (Q 0 : Measure ℝ))).measurable.add
    ((hv.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Duhamel density at a fixed date. The signed expression is identified
before taking its positive part, so the integral formula stays usable. -/
theorem PriceEquation.density (hQ : PriceEquation a T Q) (ha : Measurable a)
    (hlo : 0 < lo) (hb : ∀ s ∈ Icc 0 T, ∀ x, a (s,x) ∈ Icc lo hi)
    (hl : ∀ s ∈ Icc 0 T, LipschitzWith K (fun x => a (s,x)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Integrable (fun y => duhamel a Q (t,y)) ∧ (∀ᵐ y, 0 ≤ duhamel a Q (t,y)) ∧
      (Q t : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (duhamel a Q (t,y))) := by
  let Z := fun z : ℝ × ℝ => scalarTerminalFrozenGaussian a 0 t z.1 z.2
  have hb' (s : ℝ) (hs : s ∈ Icc 0 t) (x : ℝ) := hb s ⟨hs.1,hs.2.trans ht.2⟩ x
  have hl' : ∀ᵐ s ∂volume.restrict (Icc 0 t), LipschitzWith K (fun x => a (s,x)) :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => hl s ⟨hs.1,hs.2.trans ht.2⟩
  have hz : Measurable (fun z : ℝ × ℝ => (((0:ℝ),t),z)) := measurable_const.prodMk measurable_id
  have hZm : Measurable Z := (scalarTerminalFrozenGaussian_joint_measurable a ha).comp hz
  have hZi (x : ℝ) : Integrable (fun y => Z (x,y)) :=
    scalarTerminalFrozenGaussian_integrable_terminal a ha lo hi t x ht.1 hlo hb'
  have hZb (x : ℝ) : (∫ y, |Z (x,y)|) ≤ scalarFrozenLeadingBudget lo hi t :=
    scalarTerminalFrozenGaussian_terminal_L1_bound a ha lo hi t ht.1 hlo hb' x
  let G := fun y => leading a Q (t,y)
  let V := fun y => ∫ s in Ioc 0 t, scalarTerminalDefectLaw Q a t (s,y)
  have hG : Integrable G := (scalar_probability_kernel_marginal_L1 (Q 0) Z hZm _ hZi hZb).1
  have hH := scalarTerminalDefectLaw_integrable Q hQ.1 a ha t lo hi ht.1 hlo hb' K hl'
  have hV : Integrable V := hH.integral_prod_right
  have hi' : Integrable (fun y => duhamel a Q (t,y)) := hG.add hV
  refine ⟨hi',density_from_smooth (Q t)
    ((measurable_duhamel ha hQ.1).comp (measurable_const.prodMk measurable_id)) hi' ?_⟩
  intro f
  have hf := f.1.continuous.measurable
  have hB (y) := f.1.norm_coe_le_norm y
  have hg := hG.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hB)
  have hv := hV.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hB)
  have hfub : (∫ y, f.1 y * V y) =
      ∫ s in 0..t, ∫ y, f.1 y * scalarTerminalDefectLaw Q a t (s,y) := by
    have hh := scalarTerminalDefectLaw_bounded_integrable Q hQ.1 a ha t lo hi ht.1 hlo hb'
      K hl' f.1 hf ‖f.1‖ hB
    simp only [V,intervalIntegral.integral_of_le ht.1.le,← integral_const_mul]
    exact (integral_integral_swap hh).symm
  have hinit : (∫ y, f.1 y * G y) =
      ∫ x, (∫ y, f.1 y * scalarTerminalFrozenGaussian a 0 t x y) ∂(Q 0 : Measure ℝ) :=
    scalar_probability_kernel_bounded_pairing (Q 0) Z hZm _ hZi hZb f.1 hf _ hB
  change (∫ y, f.1 y * (G y + V y)) = _
  simp_rw [mul_add]
  rw [integral_add hg hv,hfub,hinit]
  exact (scalar_curve_weak_duhamel_compact Q hQ.1 a ha t lo hi ht.1 hlo hb' K hl'
    (fun φ hφ hk u hu => hQ.2 φ hφ hk u ⟨hu.1,hu.2.trans ht.2⟩) f.1 f.2.1 f.2.2).symm

end
end LSV.Calibration.V5
