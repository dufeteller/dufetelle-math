import Foundations.Analysis.ForcedFourierSource
import Foundations.Analysis.L2SpectralMultiplier

/-! Damped diagonal evolution with a source in divergence form. -/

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

end DufetelleMath.Analysis
