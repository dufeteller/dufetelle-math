/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.EntropyTails
import Foundations.MeasureTheory.GlobalL1Exhaustion

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Global entropy convergence on an infinite domain from the actual book
estimates: any m>1 density moment (in particular 7/4), the W² position moment,
and local finite-measure sublevels. No uniform global L² estimate or lower
bound on a scalar marginal is used. Spatial tails are PROVED internally. -/
theorem global_entropy_L1 (pn : ℕ → Ω → ℝ) (p W : Ω → ℝ) (m Cm Cw : ℝ)
    (hmpos : 1 < m) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hW : Measurable W) (hWone : ∀ x, 1 ≤ W x)
    (hfinite : ∀ N : ℕ, IsFiniteMeasure (μ.restrict {x | W x ≤ (N:ℝ)+1}))
    (href : Integrable (fun x => Real.exp (-W x-1)) μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hpae : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hpm : ∀ n, Integrable (fun x => (pn n x)^m) μ)
    (hpmb : ∀ n, (∫ x, (pn n x)^m ∂μ) ≤ Cm)
    (hWm : ∀ n, Integrable (fun x => (W x)^2*pn n x) μ)
    (hWmb : ∀ n, (∫ x, (W x)^2*pn n x ∂μ) ≤ Cw) :
    Integrable (fun x => p x*Real.log (p x)) μ ∧
    Tendsto (fun n => ∫ x, |pn n x*Real.log (pn n x)-p x*Real.log (p x)| ∂μ)
      atTop (𝓝 0) := by
  have hpp' : ∀ᵐ x ∂μ, 0 ≤ p x := by
    filter_upwards [ae_all_iff.mpr hpp,hpae] with x hx ht
    exact ge_of_tendsto ht (Eventually.of_forall hx)
  have hmt : ∀ᵐ x ∂μ, Tendsto (fun n => (pn n x)^m) atTop (𝓝 ((p x)^m)) :=
    hpae.mono (fun x hx => hx.rpow_const (Or.inr (by linarith : 0 ≤ m)))
  have hmlim := nonnegative_fatou_bound (fun n x => (pn n x)^m) (fun x => (p x)^m) Cm
    hpm ((Real.continuous_rpow_const (by linarith : 0 ≤ m)).comp_aestronglyMeasurable hp.aestronglyMeasurable)
    (fun n => (hpp n).mono (fun x hx => Real.rpow_nonneg hx _))
    (hpp'.mono (fun x hx => Real.rpow_nonneg hx _)) hpmb hmt
  have hwlim := nonnegative_fatou_bound (fun n x => (W x)^2*pn n x)
    (fun x => (W x)^2*p x) Cw hWm ((hW.aestronglyMeasurable.pow 2).mul hp.aestronglyMeasurable)
    (fun n => (hpp n).mono (fun x hx => mul_nonneg (sq_nonneg _) hx))
    (hpp'.mono (fun x hx => mul_nonneg (sq_nonneg _) hx)) hWmb
    (hpae.mono (fun x hx => hx.const_mul ((W x)^2)))
  have hWone' : ∀ᵐ x ∂μ, 1 ≤ W x := Eventually.of_forall hWone
  have hen (n : ℕ) : Integrable (fun x => pn n x*Real.log (pn n x)) μ :=
    (entropy_parts_integrable (pn n) W m hmpos (hpn n) hW.aestronglyMeasurable
      (hpp n) hWone' (hpm n) (hWm n) href).2.2
  have he : Integrable (fun x => p x*Real.log (p x)) μ :=
    (entropy_parts_integrable p W m hmpos hp hW.aestronglyMeasurable
      hpp' hWone' hmlim.1 hwlim.1 href).2.2
  refine ⟨he,?_⟩
  let A := fun N : ℕ => {x | W x ≤ (N:ℝ)+1}
  have hA (N : ℕ) : MeasurableSet (A N) := measurableSet_le hW measurable_const
  apply global_L1_of_local_tight (fun n x => pn n x*Real.log (pn n x))
    (fun x => p x*Real.log (p x)) A hen he hA
    (hpae.mono (fun x hx => Real.continuous_mul_log.continuousAt.tendsto.comp hx))
  · intro ε hε
    have hCm : 0 ≤ Cm := (integral_nonneg_of_ae ((hpp 0).mono
      (fun x hx => Real.rpow_nonneg hx m))).trans (hpmb 0)
    let η := ε/(4*(Cm+1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨K,hK,hgrowth⟩ := positive_entropy_growth m η hmpos hη
    have hcost : η*Cm ≤ ε/4 := by
      dsimp [η]
      calc
        _ = (ε*Cm)/(4*(Cm+1)) := by ring
        _ ≤ ε/4 := (div_le_iff₀ (by positivity : 0 < 4*(Cm+1))).mpr (by nlinarith)
    have hRtop : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hrate : Tendsto (fun N : ℕ => (K+1)*Cw/((N:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using hRtop.inv_tendsto_atTop.const_mul ((K+1)*Cw)
    have hrefTail := integrable_sublevel_tail_tendsto (fun x => Real.exp (-W x-1)) W href hW
    have hsum := hrate.add hrefTail
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hsum (ε/2) (by linarith)
    have hsmall : (K+1)*Cw/((N:ℝ)+1)+(∫ x in {x | (N:ℝ)+1 < W x}, Real.exp (-W x-1) ∂μ) < ε/2 := by
      have hh := hN N le_rfl
      simp only [add_zero,Real.dist_eq,sub_zero] at hh
      exact (le_abs_self _).trans_lt hh
    refine ⟨N,?_⟩
    intro n
    have hb := absolute_entropy_tail (pn n) W ((N:ℝ)+1) m η K Cm Cw hmpos (by have hh : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      (le_of_lt hη) hK (hpn n) hW.aestronglyMeasurable (hpp n) hWone'
      (hpm n) (hpmb n) (hWm n) (hWmb n) href hgrowth
    have heq : (A N)ᶜ = {x | (N:ℝ)+1 < W x} := by ext x; simp only [A,mem_compl_iff,mem_setOf_eq,not_le]
    rw [heq]
    linarith
  · intro N
    letI : IsFiniteMeasure (μ.restrict (A N)) := hfinite N
    have hmb (n : ℕ) : (∫ x in A N, (pn n x)^m ∂μ) ≤ Cm :=
      (setIntegral_le_integral (hpm n) ((hpp n).mono (fun x hx => Real.rpow_nonneg hx m))).trans (hpmb n)
    have hCm : 0 ≤ Cm := (integral_nonneg_of_ae ((hpp 0).mono
      (fun x hx => Real.rpow_nonneg hx m))).trans (hpmb 0)
    exact (entropy_vitali_of_integrable_power (μ := μ.restrict (A N)) pn p m Cm hmpos
      (fun n => (hpn n).aestronglyMeasurable.restrict) (fun n => (hpm n).restrict) hCm hmb
      (fun n => (hpp n).filter_mono ae_restrict_le) (hpae.filter_mono ae_restrict_le)).2


theorem isFiniteMeasure_restrict_sublevel_of_exp_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (W : Ω → ℝ)
    (hW : Measurable W) (href : Integrable (fun x => Real.exp (-W x - 1)) μ) (R : ℝ) :
    IsFiniteMeasure (μ.restrict {x | W x ≤ R}) := by
  let A := {x | W x ≤ R}
  let c := ENNReal.ofReal (Real.exp (-R - 1))
  have hA : MeasurableSet A := measurableSet_le hW measurable_const
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hle : ∀ᵐ x ∂μ.restrict A, c ≤ ENNReal.ofReal (Real.exp (-W x - 1)) := by
    filter_upwards [ae_restrict_mem hA] with x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (neg_le_neg hx) 1
  have hlt : c * (μ.restrict A) univ < ∞ := by
    rw [← lintegral_const]
    exact (lintegral_mono_ae hle).trans_lt (by
      simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using
        (href.restrict (s := A)).hasFiniteIntegral)
  constructor
  by_contra! ht
  have he : (μ.restrict A) univ = ∞ := top_unique ht
  simp [he, hc] at hlt

/-- An integrable exponential reference gives finite-measure sublevels. -/
theorem global_entropy_L1_of_integrable_reference (pn : ℕ → Ω → ℝ) (p W : Ω → ℝ) (m Cm Cw : ℝ)
    (hmpos : 1 < m) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hW : Measurable W) (hWone : ∀ x, 1 ≤ W x)
    (href : Integrable (fun x => Real.exp (-W x-1)) μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hpae : ∀ᵐ x ∂μ, Tendsto (fun n => pn n x) atTop (𝓝 (p x)))
    (hpm : ∀ n, Integrable (fun x => (pn n x)^m) μ)
    (hpmb : ∀ n, (∫ x, (pn n x)^m ∂μ) ≤ Cm)
    (hWm : ∀ n, Integrable (fun x => (W x)^2*pn n x) μ)
    (hWmb : ∀ n, (∫ x, (W x)^2*pn n x ∂μ) ≤ Cw) :
    Integrable (fun x => p x*Real.log (p x)) μ ∧
    Tendsto (fun n => ∫ x, |pn n x*Real.log (pn n x)-p x*Real.log (p x)| ∂μ)
      atTop (𝓝 0) :=
  global_entropy_L1 pn p W m Cm Cw hmpos hpn hp hW hWone
    (fun N => isFiniteMeasure_restrict_sublevel_of_exp_integrable W hW href ((N : ℝ) + 1))
    href hpp hpae hpm hpmb hWm hWmb

end
end LSV
