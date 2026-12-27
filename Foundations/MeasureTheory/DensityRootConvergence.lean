/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence of the square roots used in the full conditional
entropy inequality. The statements include vanishing limit densities. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem real_L2_norm_sq {f : X → ℝ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx, pow_two]

theorem density_sqrt_memLp_two {p : X → ℝ} (hp : Integrable p μ)
    (hn : 0 ≤ᵐ[μ] p) : MemLp (fun x => Real.sqrt (p x)) 2 μ := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hp.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  exact hp.congr (hn.mono (fun x hx => (Real.sq_sqrt hx).symm))

private theorem sqrt_sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a-Real.sqrt b)^2 ≤ |a-b| := by
  rcases le_total a b with h | h
  · have hs := Real.sqrt_le_sqrt h
    have hprod := mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hs)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hprod]
  · have hs := Real.sqrt_le_sqrt h
    have hprod := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hs)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hprod]

/-- Strong (L^1) convergence of nonnegative densities implies strong (L^2)
convergence of their square roots, on the whole sequence. -/
theorem tendsto_L2_sqrt_of_L1 {l : Filter ℕ} (p : ℕ → X → ℝ) (P : X → ℝ)
    (hi : ∀ n, Integrable (p n) μ) (hI : Integrable P μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] p n) (hP : 0 ≤ᵐ[μ] P)
    (h : Tendsto (fun n => ∫ x, |p n x-P x| ∂μ) l (𝓝 0)) :
    let r := fun n x => Real.sqrt (p n x)
    let R := fun x => Real.sqrt (P x)
    let hr := fun n => density_sqrt_memLp_two (hi n) (hp n)
    let hR := density_sqrt_memLp_two hI hP
    Tendsto (fun n => (hr n).toLp (r n)) l (𝓝 (hR.toLp R)) := by
  intro r R hr hR
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun n => ‖(hr n).toLp (r n)-hR.toLp R‖^2) l (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h
    rw [← (hr n).toLp_sub hR, real_L2_norm_sq]
    exact integral_mono_ae (((hr n).sub hR).integrable_sq) ((hi n).sub hI).abs
      ((hp n).mp (hP.mono (fun x hP hp => sqrt_sub_sq_le hp hP)))
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using ht

/-- Bounded, almost everywhere convergent multipliers preserve strong
(L^2) convergence. In particular this applies to the Fourier entropy
sources, which are a bounded coefficient times a square root. -/
theorem tendsto_L2_mul_bounded_ae (c u : ℕ → X → ℝ) (C U : X → ℝ)
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hC : AEStronglyMeasurable C μ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hU : MemLp U 2 μ)
    (B : ℝ)
    (hcb : ∀ n, ∀ᵐ x ∂μ, |c n x| ≤ B) (hCb : ∀ᵐ x ∂μ, |C x| ≤ B)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => c n x) atTop (𝓝 (C x)))
    (hs : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hU.toLp U))) :
    let hc₂ := fun n => memLp_top_of_bound (hc n) B (by simpa only [Real.norm_eq_abs] using hcb n)
    let hC₂ := memLp_top_of_bound hC B (by simpa only [Real.norm_eq_abs] using hCb)
    Tendsto (fun n => ((hc₂ n).mul (r := 2) (hu n)).toLp (fun x => c n x*u n x)) atTop
      (𝓝 ((hC₂.mul (r := 2) hU).toLp (fun x => C x*U x))) := by
  intro hc₂ hC₂
  let f := fun n x => c n x*(u n x-U x)
  let g := fun n x => (c n x-C x)*U x
  have hf (n : ℕ) : MemLp (f n) 2 μ := (hc₂ n).mul ((hu n).sub hU)
  have hg (n : ℕ) : MemLp (g n) 2 μ := ((hc₂ n).sub hC₂).mul hU
  have hs' := tendsto_iff_norm_sub_tendsto_zero.mp hs
  have hf' : Tendsto (fun n => ‖(hf n).toLp (f n)‖^2) atTop (𝓝 0) := by
    have h := (hs'.pow 2).const_mul (B^2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h
    rw [real_L2_norm_sq, ← (hu n).toLp_sub hU, real_L2_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (hf n).integrable_sq (((hu n).sub hU).integrable_sq.const_mul _) ?_
    filter_upwards [hcb n] with x hx
    dsimp [f]
    rw [mul_pow]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hg' : Tendsto (fun n => ‖(hg n).toLp (g n)‖^2) atTop (𝓝 0) := by
    simp_rw [real_L2_norm_sq]
    rw [← integral_zero (α := X) (G := ℝ) (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x => (2*B)^2*(U x)^2)
    · exact fun n => (hg n).integrable_sq.aestronglyMeasurable
    · exact hU.integrable_sq.const_mul _
    · intro n
      filter_upwards [hcb n,hCb] with x hx hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [g]
      rw [mul_pow]
      have h := (abs_sub _ _).trans (add_le_add hx hy)
      have hb : |c n x-C x| ≤ 2*B := h.trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · filter_upwards [hae] with x hx
      simpa only [sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((hx.sub_const (C x)).mul_const (U x)).pow 2)
  have hnorm {v : ℕ → ℝ} (hn : ∀ n, 0 ≤ v n)
      (hsq : Tendsto (fun n => (v n)^2) atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (hn _)] using ht
  have hf₀ := hnorm (fun _ => norm_nonneg _) hf'
  have hg₀ := hnorm (fun _ => norm_nonneg _) hg'
  have hsum := hf₀.add hg₀
  simp only [add_zero] at hsum
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  have he : c n * u n - C * U = f n+g n := by
    ext x
    dsimp [f,g]
    ring
  change ‖((hc₂ n).mul (r := 2) (hu n)).toLp (c n*u n)-
    (hC₂.mul (r := 2) hU).toLp (C*U)‖ ≤ _
  rw [← ((hc₂ n).mul (r := 2) (hu n)).toLp_sub (hC₂.mul (r := 2) hU)]
  have he' : ((hf n).add (hg n)).toLp (f n+g n) =
      (hf n).toLp (f n)+(hg n).toLp (g n) := (hf n).toLp_add (hg n)
  have hLp : (((hc₂ n).mul (r := 2) (hu n)).sub (hC₂.mul (r := 2) hU)).toLp
      (c n*u n-C*U) = ((hf n).add (hg n)).toLp (f n+g n) := by
    congr 1
  rw [hLp,he']
  exact norm_add_le _ _


/-- The preceding multiplier limit needs only convergence in measure on
the selected sequence. Each subsubsequence used in the proof keeps the
same limit in (L^2). -/
theorem tendsto_L2_mul_bounded_inMeasure (c u : ℕ → X → ℝ) (C U : X → ℝ)
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hC : AEStronglyMeasurable C μ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hU : MemLp U 2 μ)
    (B : ℝ)
    (hcb : ∀ n, ∀ᵐ x ∂μ, |c n x| ≤ B) (hCb : ∀ᵐ x ∂μ, |C x| ≤ B)
    (hae : TendstoInMeasure μ c atTop C)
    (hs : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hU.toLp U))) :
    let hc₂ := fun n => memLp_top_of_bound (hc n) B (by simpa only [Real.norm_eq_abs] using hcb n)
    let hC₂ := memLp_top_of_bound hC B (by simpa only [Real.norm_eq_abs] using hCb)
    Tendsto (fun n => ((hc₂ n).mul (r := 2) (hu n)).toLp (fun x => c n x*u n x)) atTop
      (𝓝 ((hC₂.mul (r := 2) hU).toLp (fun x => C x*U x))) := by
  intro hc₂ hC₂
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨s,hs',ha⟩ := (hae.comp hf).exists_seq_tendsto_ae
  refine ⟨s,?_⟩
  exact tendsto_L2_mul_bounded_ae (c ∘ f ∘ s) (u ∘ f ∘ s) C U
    (fun n => hc (f (s n))) hC (fun n => hu (f (s n))) hU B (fun n => hcb (f (s n))) hCb
    ha (hs.comp (hf.comp hs'.tendsto_atTop))

/-- Convergence of integrated absolute differences gives convergence in
measure for real fields. -/
theorem tendstoInMeasure_of_integral_abs_sub_tendsto_zero
    (f : ℕ → X → ℝ) (F : X → ℝ) (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ)
    (h : Tendsto (fun n => ∫ x, |f n x-F x| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop F := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ℝ≥0∞) ≠ 0)
  have hi (n : ℕ) : MemLp (f n-F) 1 μ := memLp_one_iff_integrable.mpr ((hf n).sub hF)
  rw [← ENNReal.tendsto_toReal_iff (fun n => (hi n).eLpNorm_ne_top) (by simp)]
  simp only [ENNReal.toReal_zero]
  have he (n : ℕ) : (eLpNorm (f n-F) 1 μ).toReal = ∫ x, |f n x-F x| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hf n).sub hF).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm ((hf n).sub hF).aestronglyMeasurable]
    simp only [Pi.sub_apply,Real.norm_eq_abs]
  simpa only [he] using h

end LSV
