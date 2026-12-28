/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierSource
import Foundations.Analysis.L2SpectralMultiplier

/-! Damped diagonal evolution with divergence-form forcing and
stronger spectral regularity for square-integrable value forcing. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.Analysis

/-- An L² value field and two L² flux fields give a continuous solution of
the damped modal equations. The two spectral derivatives are genuine
Bochner L² fields having the corresponding coefficients simultaneously. -/
theorem exists_damped_fourier_evolution_L2_weighted {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (v₀ v₁ v₂ : ℝ → H) (rate : ι → ℂ) (c d : ι → ℂ)
    (M : ℝ) (hM : 1 ≤ M) (h₁ : ∀ i, 1 ≤ -(rate i).re)
    (hc : ∀ i, ‖c i‖ ^ 2 ≤ M * (-(rate i).re))
    (hd : ∀ i, ‖d i‖ ^ 2 ≤ M * (-(rate i).re))
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioc 0 T))) (hv₁ : MemLp v₁ 2 (volume.restrict (Ioc 0 T)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let F (i : ι) (s : ℝ) := ⟪b i,v₀ s⟫_ℂ + c i * ⟪b i,v₁ s⟫_ℂ + d i * ⟪b i,v₂ s⟫_ℂ
    ∃ U X Y : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp X 2 μ ∧ MemLp Y 2 μ ∧
      (∀ᵐ s ∂μ, ∀ i, ⟪b i,X s⟫_ℂ = c i * ⟪b i,U s⟫_ℂ ∧
        ⟪b i,Y s⟫_ℂ = d i * ⟪b i,U s⟫_ℂ) ∧
      (∀ᵐ s ∂μ, ∀ i, HasDerivAt (fun t => ⟪b i,U t⟫_ℂ) (rate i * ⟪b i,U s⟫_ℂ + F i s) s) ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪b i,U t⟫_ℂ = ∫ s in 0..t, rate i * ⟪b i,U s⟫_ℂ + F i s) ∧
      ∀ t ∈ Icc 0 T, ‖U t‖ ^ 2 ≤ (3 * M) * ∫ s in 0..T, ‖v₀ s‖ ^ 2 + ‖v₁ s‖ ^ 2 + ‖v₂ s‖ ^ 2 := by
  intro μ F
  let A (i : ι) := -(rate i).re
  have hr (i : ι) : (rate i).re < 0 := neg_pos.mp (zero_lt_one.trans_le (h₁ i))
  let W (i : ι) := M * A i
  have hMn : 0 < M := zero_lt_one.trans_le hM
  have hWa (i : ι) : 1 ≤ W i :=
    one_le_mul_of_one_le_of_one_le hM (h₁ i)
  obtain ⟨hf,hsum,hbudget⟩ := modal_source_budget b hT v₀ v₁ v₂ W c d hWa hc hd hv₀ hv₁ hv₂
  have weight (i : ι) : (A i)⁻¹ * (∫ s in 0..T, ‖F i s‖ ^ 2) =
      M * ((W i)⁻¹ * ∫ s in 0..T, ‖F i s‖ ^ 2) := by
    dsimp only [W]
    rw [mul_inv]
    calc
      _ = (M * M⁻¹) * (A i)⁻¹ * ∫ s in 0..T, ‖F i s‖ ^ 2 := by rw [mul_inv_cancel₀ hMn.ne',one_mul]
      _ = _ := by ring
  have hs : Summable (fun i => (A i)⁻¹ * ∫ s in 0..T, ‖F i s‖ ^ 2) := by
    simpa only [weight] using hsum.mul_left M
  have hb : (∑' i, (A i)⁻¹ * ∫ s in 0..T, ‖F i s‖ ^ 2) ≤
      (3 * M) * ∫ s in 0..T, ‖v₀ s‖ ^ 2 + ‖v₁ s‖ ^ 2 + ‖v₂ s‖ ^ 2 := by
    simp_rw [weight]
    rw [tsum_mul_left, mul_comm 3 M, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbudget hMn.le
  obtain ⟨U,cU,hzero,hm,hw⟩ := exists_forcedFourier_reconstruction b rate F hT hr
    (fun i => (hf i).1) (fun i => (hf i).2) hs
  have wm : AEStronglyMeasurable U μ :=
    cU.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hfin : (∫⁻ s, ∑' i, ENNReal.ofReal (A i * ‖⟪b i,U s⟫_ℂ‖ ^ 2) ∂μ) < ∞ :=
    hw.trans_lt ENNReal.ofReal_lt_top
  have hWfin : (∫⁻ s, ∑' i, ENNReal.ofReal (W i * ‖⟪b i,U s⟫_ℂ‖ ^ 2) ∂μ) < ∞ := by
    simp_rw [W, mul_assoc, ENNReal.ofReal_mul hMn.le, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  obtain ⟨X,hX,eX,_⟩ := exists_memLp_spectralMultiplier μ b U c W hc wm hWfin
  obtain ⟨Y,hY,eY,_⟩ := exists_memLp_spectralMultiplier μ b U d W hd wm hWfin
  refine ⟨U,X,Y,cU,hzero,hX,hY,?_,?_,?_,fun t ht => (hm t ht).2.trans hb⟩
  · filter_upwards [eX,eY] with s hx hy
    exact fun i => ⟨hx i,hy i⟩
  · have he (i : ι) := (forcedFourierMode_evolution (rate i) (F i) hT (hf i).1).2.2
    have allModes := ae_all_iff.2 he
    have hInterior : ∀ᵐ s ∂μ, s ∈ Ioo 0 T := by
      change ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), s ∈ Ioo 0 T
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [allModes,hInterior] with s hs hi i
    have hn : ∀ᶠ t in nhds s, ⟪b i,U t⟫_ℂ = forcedFourierMode (rate i) (F i) t := by
      filter_upwards [mem_nhds_iff.mpr ⟨Ioo 0 T,Ioo_subset_Icc_self,isOpen_Ioo,hi⟩] with t ht
      exact (hm t ht).1 i
    rw [(hm s (Ioo_subset_Icc_self hi)).1 i]
    exact (hs i).congr_of_eventuallyEq hn
  · intro t ht i
    rw [(hm t ht).1 i, forcedFourierMode_integral_evolution (rate i) (F i) hT (hf i).1 t ht]
    apply intervalIntegral.integral_congr
    intro s hs
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    exact congrArg (fun z => rate i * z + F i s) ((hm s (hsub hs)).1 i).symm

/-- An L² value field and two L² flux fields give a continuous solution of
the damped modal equations. The two spectral derivatives are genuine
Bochner L² fields having the corresponding coefficients simultaneously. -/
theorem exists_damped_fourier_evolution_L2 {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (v₀ v₁ v₂ : ℝ → H) (rate : ι → ℂ) (c d : ι → ℂ)
    (h₁ : ∀ i, 1 ≤ -(rate i).re) (hc : ∀ i, ‖c i‖ ^ 2 ≤ -(rate i).re)
    (hd : ∀ i, ‖d i‖ ^ 2 ≤ -(rate i).re)
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioc 0 T))) (hv₁ : MemLp v₁ 2 (volume.restrict (Ioc 0 T)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let F (i : ι) (s : ℝ) := ⟪b i,v₀ s⟫_ℂ + c i * ⟪b i,v₁ s⟫_ℂ + d i * ⟪b i,v₂ s⟫_ℂ
    ∃ U X Y : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp X 2 μ ∧ MemLp Y 2 μ ∧
      (∀ᵐ s ∂μ, ∀ i, ⟪b i,X s⟫_ℂ = c i * ⟪b i,U s⟫_ℂ ∧
        ⟪b i,Y s⟫_ℂ = d i * ⟪b i,U s⟫_ℂ) ∧
      (∀ᵐ s ∂μ, ∀ i, HasDerivAt (fun t => ⟪b i,U t⟫_ℂ) (rate i * ⟪b i,U s⟫_ℂ + F i s) s) ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪b i,U t⟫_ℂ = ∫ s in 0..t, rate i * ⟪b i,U s⟫_ℂ + F i s) ∧
      ∀ t ∈ Icc 0 T, ‖U t‖ ^ 2 ≤ 3 * ∫ s in 0..T, ‖v₀ s‖ ^ 2 + ‖v₁ s‖ ^ 2 + ‖v₂ s‖ ^ 2 := by
  simpa only [one_mul,mul_one] using
    exists_damped_fourier_evolution_L2_weighted b hT v₀ v₁ v₂ rate c d 1 le_rfl h₁
      (fun i => by simpa only [one_mul] using hc i) (fun i => by simpa only [one_mul] using hd i)
      hv₀ hv₁ hv₂

/-- The dissipative part of a diagonal generator applied to the zero-trace
solution has integrated squared modal norm at most that of the source.
A pure L² forcing therefore pays for two spatial derivatives when the
negative real part grows quadratically with frequency. -/
theorem damped_fourier_dissipation_L2_budget {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T) (rate : ι → ℂ)
    (hr : ∀ i, (rate i).re < 0) (v : ℝ → H)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let f (i : ι) (t : ℝ) := ⟪b i, v t⟫_ℂ
    let B (i : ι) := (-(rate i).re) ^ 2 * ∫ t in 0..T, ‖forcedFourierMode (rate i) (f i) t‖ ^ 2
    Summable B ∧ (∑' i, B i) ≤ ∫ t, ‖v t‖ ^ 2 ∂μ := by
  intro μ f B
  have source := hasSum_integral_modal_norm_sq b v hv
  have hn (i : ι) : 0 ≤ B i := mul_nonneg (sq_nonneg _)
    (intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _))
  have control (i : ι) : B i ≤ ∫ t, ‖f i t‖ ^ 2 ∂μ := by
    let A := -(rate i).re
    have hA : 0 < A := neg_pos.mpr (hr i)
    have mf : MemLp (f i) 2 μ := (innerSL ℂ (b i)).comp_memLp' hv
    have hf := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (mf.integrable (by norm_num))
    have hf₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (mf.integrable_norm_pow (by norm_num))
    have eb := damped_forcedFourierMode_energy (rate i) (f i) hT (hr i) hf hf₂
    have hb : A * (∫ t in 0..T, ‖forcedFourierMode (rate i) (f i) t‖ ^ 2) ≤
        A⁻¹ * ∫ t in 0..T, ‖f i t‖ ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans eb
    have h := mul_le_mul_of_nonneg_left hb hA.le
    rw [← mul_assoc, ← pow_two, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at h
    simpa only [B, μ, intervalIntegral.integral_of_le hT] using h
  have hB := source.summable.of_nonneg_of_le hn control
  exact ⟨hB, (hB.tsum_le_tsum control source.summable).trans_eq source.tsum_eq⟩

/-- For value forcing, the damped mode solution admits every L² spectral
multiplier dominated by the dissipative rate. The energy bound also
controls the generator when its imaginary part has the same growth. -/
theorem exists_damped_fourier_evolution_L2_strong {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T) (rate : ι → ℂ)
    (h₁ : ∀ i, 1 ≤ -(rate i).re) (v : ℝ → H)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let A (i : ι) := -(rate i).re
    let f (i : ι) (t : ℝ) := ⟪b i, v t⟫_ℂ
    ∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪b i, U t⟫_ℂ = forcedFourierMode (rate i) (f i) t) ∧
      ∀ (σ : ι → ℂ) (K : ℝ), 0 ≤ K → (∀ i, ‖σ i‖ ^ 2 ≤ K * A i ^ 2) →
        ∃ V : ℝ → H, MemLp V 2 μ ∧ (∀ᵐ t ∂μ, ∀ i, ⟪b i, V t⟫_ℂ = σ i * ⟪b i, U t⟫_ℂ) ∧
          (∫⁻ t, ENNReal.ofReal (‖V t‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (K * ∫ t, ‖v t‖ ^ 2 ∂μ) := by
  intro μ A f
  have hr (i : ι) : (rate i).re < 0 := neg_pos.mp (zero_lt_one.trans_le (h₁ i))
  have normF (i : ι) : MemLp (f i) 2 μ := (innerSL ℂ (b i)).comp_memLp' hv
  have hf i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((normF i).integrable (by norm_num))
  have hf₂ i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    ((normF i).integrable_norm_pow (by norm_num))
  have hB : Summable (fun i => (A i)⁻¹ * ∫ t in 0..T, ‖f i t‖ ^ 2) := by
    have H := (hasSum_integral_modal_norm_sq b v hv).summable
    simp only [← intervalIntegral.integral_of_le hT] at H
    exact H.of_nonneg_of_le (fun i => mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (h₁ i)))
      (intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _)))
      (fun i => mul_le_of_le_one_left
        (intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _)) (inv_le_one_of_one_le₀ (h₁ i)))
  obtain ⟨U, cU, Uz, hm, _⟩ := exists_forcedFourier_reconstruction b rate f hT hr hf hf₂ hB
  let E (i : ι) (t : ℝ) := A i ^ 2 * ‖⟪b i, U t⟫_ℂ‖ ^ 2
  let B i := A i ^ 2 * ∫ t in 0..T, ‖forcedFourierMode (rate i) (f i) t‖ ^ 2
  obtain ⟨sB, eB⟩ := damped_fourier_dissipation_L2_budget b hT rate hr v hv
  have mU : AEStronglyMeasurable U μ :=
    cU.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have iE (i : ι) : Integrable (E i) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    refine ContinuousOn.intervalIntegrable (μ := volume) ?_
    rw [uIcc_of_le hT]
    exact continuousOn_const.mul ((((innerSL ℂ (b i)).continuous.comp_continuousOn cU).norm).pow 2)
  have nE (i : ι) (t : ℝ) : 0 ≤ E i t := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have sumE : (∫⁻ t, ∑' i, ENNReal.ofReal (E i t) ∂μ) ≤ ENNReal.ofReal (∫ t, ‖v t‖ ^ 2 ∂μ) := by
    have modeIntegral (i : ι) : (∫ t, E i t ∂μ) = B i := by
      rw [show B i = A i ^ 2 * ∫ t in 0..T, ‖forcedFourierMode (rate i) (f i) t‖ ^ 2 from rfl,
        intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
      dsimp only [E]
      rw [(hm t (Ioc_subset_Icc_self ht)).1 i]
    rw [lintegral_tsum (fun i => (iE i).aemeasurable.ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (iE _) (ae_of_all _ (nE _)), modeIntegral]
    have nB (i : ι) : 0 ≤ B i := mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _))
    rw [← ENNReal.ofReal_tsum_of_nonneg nB sB]
    exact ENNReal.ofReal_le_ofReal eB
  refine ⟨U, cU, Uz, fun t ht => (hm t ht).1, ?_⟩
  intro σ K hK hσ
  let W i := K * A i ^ 2
  have hW : (∫⁻ t, ∑' i, ENNReal.ofReal (W i * ‖⟪b i, U t⟫_ℂ‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (K * ∫ t, ‖v t‖ ^ 2 ∂μ) := by
    simp_rw [W, mul_assoc, ← show ∀ i t, E i t = A i ^ 2 * ‖⟪b i, U t⟫_ℂ‖ ^ 2 from fun _ _ => rfl,
      ENNReal.ofReal_mul hK, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  obtain ⟨V, hV, eV, bV⟩ := exists_memLp_spectralMultiplier μ b U σ W hσ mU
    (hW.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨V, hV, eV, bV.trans hW⟩

/-- If the spectral generator is represented by an L² Hilbert field,
the integrated modal equations give the zero-trace Bochner primitive
with time derivative equal to the generator plus the forcing. -/
theorem damped_fourier_evolution_eq_primitive {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T) (rate : ι → ℂ)
    (U V v : ℝ → H) (hV : MemLp V 2 (volume.restrict (Ioc 0 T)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T)))
    (hU : ∀ t ∈ Icc 0 T, ∀ i, ⟪b i, U t⟫_ℂ =
      forcedFourierMode (rate i) (fun s => ⟪b i, v s⟫_ℂ) t)
    (eV : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i, ⟪b i, V t⟫_ℂ = rate i * ⟪b i, U t⟫_ℂ) :
    ∀ t ∈ Icc 0 T, U t = ∫ s in 0..t, V s + v s := by
  intro t ht
  have iG : IntervalIntegrable (fun s => V s + v s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((hV.add hv).integrable (by norm_num))
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  apply b.repr.injective
  apply lp.ext
  funext i
  let L := innerSL ℂ (b i)
  have iF : IntervalIntegrable (fun s => ⟪b i, v s⟫_ℂ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((L.comp_memLp' hv).integrable (by norm_num))
  rw [b.repr_apply_apply, b.repr_apply_apply, hU t ht i, forcedFourierMode_integral_evolution (rate i) _ hT iF t ht]
  change _ = L (∫ s in 0..t, V s + v s)
  rw [← L.intervalIntegral_comp_comm (iG.mono_set hsub)]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have he := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) eV
  filter_upwards [he, ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs hst
  have hsI : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
  change _ = ⟪b i, V s + v s⟫_ℂ
  rw [inner_add_right, hs i, hU s hsI i]


end DufetelleMath.Analysis
