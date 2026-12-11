import Foundations.Analysis.ForcedFourierSuperposition

/-! Weighted modal bounds for a sum of square-integrable value and flux fields. -/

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

end DufetelleMath.Analysis
