/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierSuperposition
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Weighted modal bounds for square-integrable fields and continuity of
modal primitives under a summable time-integrated bound. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

private theorem weight_inv_mul_modal_source_sq_le (A : ℝ) (hA : 0 < A)
    (c d x y z : ℂ) (h₁ : 1 ≤ A) (hc : ‖c‖ ^ 2 ≤ A) (hd : ‖d‖ ^ 2 ≤ A) :
    A⁻¹ * ‖x + c * y + d * z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hn := (norm_add_le (x + c*y) (d*z)).trans
    (add_le_add (norm_add_le x (c*y)) le_rfl)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsum : (‖x‖ + ‖c*y‖ + ‖d*z‖) ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖c*y‖ ^ 2 + ‖d*z‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖x‖ - ‖c*y‖), sq_nonneg (‖x‖ - ‖d*z‖),
      sq_nonneg (‖c*y‖ - ‖d*z‖)]
  have hx : ‖x‖ ^ 2 ≤ A * ‖x‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖x‖)
  have hy : ‖c*y‖ ^ 2 ≤ A * ‖y‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg ‖y‖)
  have hz : ‖d*z‖ ^ 2 ≤ A * ‖z‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg ‖z‖)
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hA).mpr
  refine hs.trans (hsum.trans ?_)
  calc
    _ ≤ 3 * (A * ‖x‖ ^ 2 + A * ‖y‖ ^ 2 + A * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hy) hz) (by norm_num)
    _ = _ := by ring

private theorem hasSum_norm_sq_inner {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (z : H) : HasSum (fun i => ‖⟪b i,z⟫_ℂ‖ ^ 2) (‖z‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) z]
  apply (Complex.hasSum_re (b.hasSum_inner_mul_inner z z)).congr_fun
  intro i
  change ‖⟪b i,z⟫_ℂ‖ ^ 2 = (⟪z,b i⟫_ℂ * ⟪b i,z⟫_ℂ).re
  rw [← inner_conj_symm z (b i)]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The modal source given by an L² value field and two L² flux fields has a
summable inverse-damping budget. The weight only needs to dominate one and
the squares of the two Fourier multipliers. -/
theorem modal_source_budget {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (v₀ v₁ v₂ : ℝ → H) (A : ι → ℝ) (c d : ι → ℂ)
    (h₁ : ∀ i, 1 ≤ A i) (hc : ∀ i, ‖c i‖ ^ 2 ≤ A i) (hd : ∀ i, ‖d i‖ ^ 2 ≤ A i)
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioc 0 T))) (hv₁ : MemLp v₁ 2 (volume.restrict (Ioc 0 T)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioc 0 T))) :
    let f (i : ι) (s : ℝ) := ⟪b i,v₀ s⟫_ℂ + c i * ⟪b i,v₁ s⟫_ℂ + d i * ⟪b i,v₂ s⟫_ℂ
    let B (i : ι) := (A i)⁻¹ * ∫ s in 0..T, ‖f i s‖ ^ 2
    (∀ i, IntervalIntegrable (f i) volume 0 T ∧ IntervalIntegrable (fun s => ‖f i s‖ ^ 2) volume 0 T) ∧
      Summable B ∧
      (∑' i, B i) ≤ 3 * ∫ s in 0..T, ‖v₀ s‖ ^ 2 + ‖v₁ s‖ ^ 2 + ‖v₂ s‖ ^ 2 := by
  intro f B
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let q (i : ι) (v : ℝ → H) (s : ℝ) := ⟪b i,v s⟫_ℂ
  let Q (i : ι) (s : ℝ) := ‖q i v₀ s‖ ^ 2 + ‖q i v₁ s‖ ^ 2 + ‖q i v₂ s‖ ^ 2
  let S (s : ℝ) := ‖v₀ s‖ ^ 2 + ‖v₁ s‖ ^ 2 + ‖v₂ s‖ ^ 2
  have m (i : ι) (v : ℝ → H) (hv : MemLp v 2 μ) : MemLp (q i v) 2 μ :=
    (innerSL ℂ (b i)).comp_memLp' hv
  have mf (i : ι) : MemLp (f i) 2 μ :=
    ((m i v₀ hv₀).add ((m i v₁ hv₁).const_mul (c i))).add ((m i v₂ hv₂).const_mul (d i))
  have hsum (s : ℝ) : HasSum (fun i => Q i s) (S s) :=
    ((hasSum_norm_sq_inner b (v₀ s)).add (hasSum_norm_sq_inner b (v₁ s))).add
      (hasSum_norm_sq_inner b (v₂ s))
  have hnQ (i : ι) (s : ℝ) : 0 ≤ Q i s :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have iQ (i : ι) : Integrable (Q i) μ :=
    (((m i v₀ hv₀).integrable_norm_pow (by norm_num)).add
      ((m i v₁ hv₁).integrable_norm_pow (by norm_num))).add
      ((m i v₂ hv₂).integrable_norm_pow (by norm_num))
  have iS : Integrable S μ := ((hv₀.integrable_norm_pow (by norm_num)).add
    (hv₁.integrable_norm_pow (by norm_num))).add (hv₂.integrable_norm_pow (by norm_num))
  have hQsum : HasSum (fun i => ∫ s, Q i s ∂μ) (∫ s, S s ∂μ) := by
    apply hasSum_integral_of_dominated_convergence Q
      (fun i => (iQ i).aestronglyMeasurable)
      (fun i => ae_of_all _ (fun s => le_of_eq (Real.norm_of_nonneg (hnQ i s))))
      (ae_of_all _ (fun s => (hsum s).summable)) _ (ae_of_all _ hsum)
    simpa only [fun s => (hsum s).tsum_eq] using iS
  have hBloe (i : ι) : 0 ≤ B i :=
    mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (h₁ i)))
      (intervalIntegral.integral_nonneg_of_forall hT (fun s => sq_nonneg ‖f i s‖))
  have hBup (i : ι) : B i ≤ 3 * ∫ s, Q i s ∂μ := by
    dsimp only [B]
    rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae
    · exact ((mf i).integrable_norm_pow (by norm_num)).const_mul _
    · exact (iQ i).const_mul _
    exact ae_of_all _ (fun s => weight_inv_mul_modal_source_sq_le (A i)
      (zero_lt_one.trans_le (h₁ i)) (c i) (d i) (q i v₀ s) (q i v₁ s) (q i v₂ s)
      (h₁ i) (hc i) (hd i))
  have hsB : Summable B := (hQsum.summable.mul_left 3).of_nonneg_of_le hBloe hBup
  refine ⟨?_, hsB, ?_⟩
  · intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ⟨(mf i).integrable (by norm_num), (mf i).integrable_norm_pow (by norm_num)⟩
  · rw [intervalIntegral.integral_of_le hT, ← hQsum.tsum_eq, ← tsum_mul_left]
    exact hsB.tsum_le_tsum hBup (hQsum.summable.mul_left 3)

private theorem norm_sq_modal_primitive_le {f : ℝ → ℂ} {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) (hgn : ∀ t, 0 ≤ g t)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      2 * ‖∫ s in 0..t, f s‖ * ‖f t‖ ≤ g t) :
    ∀ t ∈ Icc 0 T, ‖∫ s in 0..t, f s‖ ^ 2 ≤ ∫ s in 0..T, g s := by
  have eq (s : ℝ) : forcedFourierMode 0 f s = ∫ q in 0..s, f q := by
    simp [forcedFourierMode]
  let u := forcedFourierMode 0 f
  have hu := forcedFourierMode_evolution 0 f hT hf
  have he := forcedFourierMode_norm_sq_absolutelyContinuous 0 f hf
  intro t ht
  have sub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have htE := he.mono sub
  have hD : ∀ᵐ s ∂volume.restrict (Ioc 0 T), deriv (fun s => ‖u s‖ ^ 2) s ≤ g s := by
    filter_upwards [h, hu.2.2] with s hgs hds
    have hd : HasDerivAt u (f s) s := by simpa [u] using hds
    rw [hd.norm_sq.deriv]
    have hb : ⟪u s, f s⟫_ℝ ≤ ‖u s‖ * ‖f s‖ := real_inner_le_norm _ _
    exact (by nlinarith only [hb] : 2 * ⟪u s, f s⟫_ℝ ≤ 2 * ‖u s‖ * ‖f s‖).trans
      (by simpa only [u, eq] using hgs)
  have hsmall : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv (fun s => ‖u s‖ ^ 2) s ≤ g s := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hD
  have hm := intervalIntegral.integral_mono_ae_restrict ht.1 htE.intervalIntegrable_deriv
    (hg.mono_set sub) hsmall
  rw [htE.integral_deriv_eq_sub, hu.1, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hm
  rw [← eq]
  exact hm.trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ hgn) hg)

/-- Parseval's identity integrated in time for a square-integrable Hilbert field. -/
theorem hasSum_integral_modal_norm_sq {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {μ : Measure ℝ} (v : ℝ → H) (hv : MemLp v 2 μ) :
    HasSum (fun i => ∫ t, ‖⟪b i, v t⟫_ℂ‖ ^ 2 ∂μ) (∫ t, ‖v t‖ ^ 2 ∂μ) := by
  let q (i : ι) (t : ℝ) := ‖⟪b i, v t⟫_ℂ‖ ^ 2
  have hq (t : ℝ) : HasSum (fun i => q i t) (‖v t‖ ^ 2) := hasSum_norm_sq_inner b (v t)
  have iq (i : ι) : Integrable (q i) μ :=
    ((innerSL ℂ (b i)).comp_memLp' hv).integrable_norm_pow (by norm_num)
  apply hasSum_integral_of_dominated_convergence q
    (fun i => (iq i).aestronglyMeasurable)
    (fun i => ae_of_all _ (fun t => le_of_eq (Real.norm_of_nonneg (sq_nonneg _))))
    (ae_of_all _ (fun t => (hq t).summable)) _ (ae_of_all _ hq)
  simpa only [fun t => (hq t).tsum_eq] using hv.integrable_norm_pow (by norm_num)

/-- Two square-integrable comparison fields control the uniform modal
energy of the primitives and yield a continuous zero-trace Hilbert curve. -/
theorem exists_continuous_modal_primitive {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T) (f : ι → ℝ → ℂ)
    (v w : ℝ → H) (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hf : ∀ i, IntervalIntegrable (f i) volume 0 T)
    (h : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ‖∫ s in 0..t, f i s‖ * ‖f i t‖ ≤ ‖⟪b i, v t⟫_ℂ‖ * ‖⟪b i, w t⟫_ℂ‖) :
    ∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      ∀ t ∈ Icc 0 T, ∀ i, ⟪b i, U t⟫_ℂ = ∫ s in 0..t, f i s := by
  let μ := volume.restrict (Ioc 0 T)
  let u (i : ι) (t : ℝ) := ∫ s in 0..t, f i s
  let g (i : ι) (t : ℝ) := ‖⟪b i, v t⟫_ℂ‖ ^ 2 + ‖⟪b i, w t⟫_ℂ‖ ^ 2
  let B (i : ι) := ∫ t in 0..T, g i t
  have ig (i : ι) : Integrable (g i) μ :=
    (((innerSL ℂ (b i)).comp_memLp' hv).integrable_norm_pow (by norm_num)).add
      (((innerSL ℂ (b i)).comp_memLp' hw).integrable_norm_pow (by norm_num))
  have sumB : Summable B := by
    have hs := (hasSum_integral_modal_norm_sq b v hv).add (hasSum_integral_modal_norm_sq b w hw)
    have eq (i : ι) : B i = (∫ t, ‖⟪b i,v t⟫_ℂ‖ ^ 2 ∂μ) + ∫ t, ‖⟪b i,w t⟫_ℂ‖ ^ 2 ∂μ := by
      rw [show B i = ∫ t in 0..T, g i t from rfl, intervalIntegral.integral_of_le hT]
      exact MeasureTheory.integral_add
        (((innerSL ℂ (b i)).comp_memLp' hv).integrable_norm_pow (by norm_num))
        (((innerSL ℂ (b i)).comp_memLp' hw).integrable_norm_pow (by norm_num))
    exact (hs.congr_fun eq).summable
  have cu (i : ι) : ContinuousOn (u i) (Icc 0 T) := by
    simpa only [u, uIcc_of_le hT] using continuousOn_primitive_interval' (hf i) left_mem_uIcc
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) : ‖u i t‖ ^ 2 ≤ B i := by
    apply norm_sq_modal_primitive_le hT (hf i)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (ig i))
      (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)) _ t ht
    filter_upwards [h i] with t ht
    dsimp only [g]
    nlinarith only [ht, sq_nonneg (‖⟪b i, v t⟫_ℂ‖ - ‖⟪b i, w t⟫_ℂ‖)]
  obtain ⟨U, cU, eU⟩ := LSV.continuousOn_hilbert_of_modes b (Icc 0 T) u B sumB cu hb
  refine ⟨U, cU, ?_, eU⟩
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_zero_right, eU 0 ⟨le_rfl, hT⟩ i]
  exact intervalIntegral.integral_same

/-- Parseval in squared Bochner norm, as a nonnegative spectral sum. -/
theorem tsum_ofReal_integral_modal_norm_sq {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : HilbertBasis ι ℂ E)
    {μ : Measure ℝ} (f : ℝ → E) (hf : MemLp f 2 μ) :
    ∑' i, ENNReal.ofReal (∫ t, ‖⟪b i,f t⟫_ℂ‖ ^ 2 ∂μ) = ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) := by
  have h := hasSum_integral_modal_norm_sq b f hf
  have hn (i : ι) : 0 ≤ ∫ t, ‖⟪b i,f t⟫_ℂ‖ ^ 2 ∂μ := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn h.summable, h.tsum_eq]

/-- The order-two Bochner norm squared is the integral of the squared norm. -/
theorem integral_sq_norm_lp {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {μ : Measure A} (f : Lp E 2 μ) : (∫ t, ‖f t‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [Lp.norm_def]
  change (∫ t, ‖f t‖ ^ 2 ∂μ) = (lpNorm f 2 μ) ^ 2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (MeasureTheory.integral_nonneg (μ := μ) (fun t => sq_nonneg ‖f t‖))).symm

end DufetelleMath.Analysis
