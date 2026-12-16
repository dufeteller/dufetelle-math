import Foundations.Probability.MartingaleQuadraticIncrement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

/-! Martingale cancellation and remainder budgets on fixed-correlation windows. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

private theorem integral_past_test_mul_zero_condExp
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀) {F Z : Ω → ℝ} (hF : StronglyMeasurable[m] F)
    (hZ : Integrable Z μ) (hFZ : Integrable (F*Z) μ)
    (hz : μ[Z | m] =ᵐ[μ] 0) :
    (∫ w, F w * Z w ∂μ) = 0 := by
  let _ : MeasurableSpace Ω := m₀
  have h := condExp_mul_of_stronglyMeasurable_left hF hFZ hZ
  change (∫ w, (F*Z) w ∂μ) = 0
  rw [← integral_condExp (μ := μ) (f := F*Z) hm]
  calc
    _ = ∫ _ : Ω, (0:ℝ) ∂μ := integral_congr_ae <| by
      filter_upwards [h,hz] with w hw hzw
      change (μ[F*Z | m]) w = F w * (μ[Z | m]) w at hw
      rw [hw,hzw,Pi.zero_apply,mul_zero]
    _ = _ := integral_zero _ _

/-- Conditional first and second moment identities remove the
two martingale terms from the derivative of the reserved convolution.
The remainder keeps the cubic and quartic time factors explicitly. -/
theorem fixedCorrelation_window_derivative_martingale_expansion
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M Q : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t w => (M t w)^2-Q t w) ℱ μ)
    (h₂ : ∀ t, MemLp (M t) 2 μ) {s t : ι} (hst : s ≤ t)
    (A B H : Ω → ℝ) (hA : StronglyMeasurable[ℱ s] A) (hB : StronglyMeasurable[ℱ s] B) :
    let N := M t-M s
    let I := Q t-Q s
    let R := fun w => N w-I w/2
    let D := N-I
    let err := fun w => B w*(-3/2*(N w*I w)+(I w)^2/2) + H w*D w
    Integrable (A*N) μ → Integrable (B*(N^2-I)) μ →
    Integrable ((B-A)*I) μ → Integrable err μ →
      (∫ w, (A w+B w*R w+H w)*D w ∂μ) = (∫ w, (B w-A w)*I w ∂μ)+∫ w, err w ∂μ := by
  intro N I R D err hAN hBN hBI hErr
  have hN := LSV.martingale_increment_condExp_zero μ ℱ M hM s t hst
  have hNI := LSV.martingale_quadratic_increment_condExp_zero μ ℱ M Q hM hQ h₂ s t hst
  have hQi (v : ι) : Integrable (Q v) μ := by
    convert (h₂ v).integrable_sq.sub (hQ.integrable v) using 1
    funext w
    simp only [Pi.sub_apply]
    ring
  have hNIi : Integrable (N^2-I) μ :=
    ((h₂ t).sub (h₂ s)).integrable_sq.sub ((hQi t).sub (hQi s))
  have hA₀ := integral_past_test_mul_zero_condExp μ (ℱ s) (ℱ.le s) hA
    ((hM.integrable t).sub (hM.integrable s)) hAN hN
  have hB₀ := integral_past_test_mul_zero_condExp μ (ℱ s) (ℱ.le s) hB hNIi hBN hNI
  have he : (fun w => (A w+B w*R w+H w)*D w) =
      A*N+B*(N^2-I)+((B-A)*I)+err := by
    funext w
    simp only [R,D,err,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    ring
  change integral μ (A*N) = 0 at hA₀
  change integral μ (B*(N^2-I)) = 0 at hB₀
  rw [he,integral_add' ((hAN.add hBN).add hBI) hErr,integral_add' (hAN.add hBN) hBI,
    integral_add' hAN hBN,hA₀,hB₀,zero_add,zero_add]
  rfl

private theorem lpNorm_real_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hf : MemLp f p μ) (hg : MemLp g q μ) :
    lpNorm (f*g) r μ ≤ lpNorm f p μ * lpNorm g q μ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (f := f) (g := g)
    (p := p) (q := q) (r := r) (fun (x y : ℝ) => x*y) 1
    (continuous_fst.mul continuous_snd) hf.aestronglyMeasurable hg.aestronglyMeasurable
    (ae_of_all _ fun w => by simp [norm_mul])
  simp only [ENNReal.coe_one,one_mul] at h
  simpa only [Pi.mul_def,ENNReal.toReal_mul,toReal_eLpNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

private theorem lpNorm_real_const_mul (c : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) :
    lpNorm (fun w => c*f w) p μ = |c| * lpNorm f p μ := by
  change lpNorm (c • f) p μ = _
  rw [lpNorm_const_smul]
  rfl

private theorem integral_abs_le_lpNorm {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : Measure Ω)
    (hf : MemLp f 1 μ) :
    |∫ w, f w ∂μ| ≤ lpNorm f 1 μ := by
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  exact norm_integral_le_integral_norm f

private theorem holderTriple_of_nnreal {a b c : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a⁻¹+b⁻¹ = c⁻¹) : ENNReal.HolderTriple (a:ℝ≥0∞) (b:ℝ≥0∞) (c:ℝ≥0∞) :=
  ⟨by rw [← ENNReal.coe_inv ha,← ENNReal.coe_inv hb,← ENNReal.coe_inv hc,← ENNReal.coe_add,h]⟩

/-- The mixed time products in the fixed-correlation derivative are
bounded in (L^1) by exactly the (L^2,L^4,L^6) moments used in the
short-window estimate. -/
theorem fixedCorrelation_window_remainder_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B C N I H : Ω → ℝ) (hB : MemLp B 2 μ) (hC : MemLp C 2 μ)
    (hN : MemLp N 6 μ) (hI : MemLp I 6 μ) (hHm : AEStronglyMeasurable H μ)
    (hBound : ∀ᵐ w ∂μ, |H w| ≤ |C w| * (N w-I w/2)^2/2) :
    let err := fun w => B w*(-3/2*(N w*I w)+(I w)^2/2) + H w*(N w-I w)
    Integrable err μ ∧
    |∫ w, err w ∂μ| ≤
      lpNorm B 2 μ*(3*lpNorm N 4 μ*lpNorm I 4 μ+(lpNorm I 4 μ)^2)/2 +
      lpNorm C 2 μ*(lpNorm N 6 μ+lpNorm I 6 μ/2)^2*(lpNorm N 6 μ+lpNorm I 6 μ)/2 := by
  intro err
  let _ : ENNReal.HolderTriple 4 4 2 := by
    exact_mod_cast (holderTriple_of_nnreal (a := 4) (b := 4) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let _ : ENNReal.HolderTriple 6 6 3 := by
    exact_mod_cast (holderTriple_of_nnreal (a := 6) (b := 6) (c := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let _ : ENNReal.HolderTriple 3 6 2 := by
    exact_mod_cast (holderTriple_of_nnreal (a := 3) (b := 6) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let _ : ENNReal.HolderTriple 2 2 1 := by
    exact_mod_cast (holderTriple_of_nnreal (a := 2) (b := 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let R := fun w => N w-I w/2
  let D := N-I
  let F := fun w => -3/2*(N w*I w)+(I w)^2/2
  have hN4 := hN.mono_exponent (show (4:ℝ≥0∞) ≤ 6 by norm_num)
  have hI4 := hI.mono_exponent (show (4:ℝ≥0∞) ≤ 6 by norm_num)
  have hNI := hN4.mul (r := 2) hI4
  have hII := hI4.mul (r := 2) hI4
  have hNi : lpNorm (N*I) 2 μ ≤ lpNorm N 4 μ*lpNorm I 4 μ := lpNorm_real_mul_le hN4 hI4
  have hIi : lpNorm (I*I) 2 μ ≤ (lpNorm I 4 μ)^2 := by simpa only [pow_two] using lpNorm_real_mul_le hI4 hI4
  have hF : MemLp F 2 μ := by
    have he : F = (fun w => (-3/2:ℝ)*(N*I) w)+(fun w => (1/2:ℝ)*(I*I) w) := by
      funext w
      simp only [F,Pi.add_apply,Pi.mul_apply]
      ring
    rw [he]
    exact (hNI.const_mul _).add (hII.const_mul _)
  have hFR : lpNorm F 2 μ ≤ (3*lpNorm N 4 μ*lpNorm I 4 μ+(lpNorm I 4 μ)^2)/2 := by
    have he : F = (fun w => (-3/2:ℝ)*(N*I) w)+(fun w => (1/2:ℝ)*(I*I) w) := by
      funext w
      simp only [F,Pi.add_apply,Pi.mul_apply]
      ring
    rw [he]
    refine (lpNorm_add_le (hNI.const_mul (-3/2:ℝ)) (by norm_num)).trans ?_
    simp only [lpNorm_real_const_mul]
    rw [abs_of_nonpos (by norm_num : (-3/2:ℝ) ≤ 0),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [mul_le_mul_of_nonneg_left hNi (by norm_num : 0 ≤ -(-3/2:ℝ)),
      mul_le_mul_of_nonneg_left hIi (by norm_num : (0:ℝ) ≤ 1/2)]
  have hR : MemLp R 6 μ := by
    change MemLp (N - (fun w => I w/2)) 6 μ
    simp_rw [div_eq_mul_inv]
    exact hN.sub (hI.mul_const ((2:ℝ)⁻¹))
  have hD : MemLp D 6 μ := hN.sub hI
  have hRL : lpNorm R 6 μ ≤ lpNorm N 6 μ+lpNorm I 6 μ/2 := by
    have h := lpNorm_sub_le hN (g := fun w => (1/2:ℝ)*I w) (by norm_num)
    have he : R = N - (fun w => (1/2:ℝ)*I w) := by
      funext w
      simp only [R,Pi.sub_apply]
      ring
    rw [he]
    simpa [lpNorm_real_const_mul,div_eq_inv_mul] using h
  have hDL : lpNorm D 6 μ ≤ lpNorm N 6 μ+lpNorm I 6 μ := lpNorm_sub_le hN (by norm_num)
  have hR₂ := hR.mul (r := 3) hR
  have hRD := hR₂.mul (r := 2) hD
  have hNrm : lpNorm ((R*R)*D) 2 μ ≤
      (lpNorm N 6 μ+lpNorm I 6 μ/2)^2*(lpNorm N 6 μ+lpNorm I 6 μ) :=
    (lpNorm_real_mul_le hR₂ hD).trans <| by
      rw [pow_two]
      exact mul_le_mul
        ((lpNorm_real_mul_le hR hR).trans (mul_le_mul hRL hRL lpNorm_nonneg (add_nonneg lpNorm_nonneg (div_nonneg lpNorm_nonneg (by norm_num)))))
        hDL lpNorm_nonneg (mul_nonneg (add_nonneg lpNorm_nonneg (div_nonneg lpNorm_nonneg (by norm_num)))
          (add_nonneg lpNorm_nonneg (div_nonneg lpNorm_nonneg (by norm_num))))
  have hFirst : MemLp (B*F) 1 μ := hB.mul hF
  have hSecond : MemLp (C*((R*R)*D)) 1 μ := hC.mul hRD
  have hDom : ∀ᵐ w ∂μ, |H w*D w| ≤ (1/2:ℝ)*|(C*((R*R)*D)) w| := by
    filter_upwards [hBound] with w hw
    simp only [Pi.mul_apply,abs_mul,R] at *
    calc
      _ ≤ (|C w| * (N w-I w/2)^2/2)*|D w| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ = _ := by rw [← pow_two,sq_abs]; ring
  have hSecMajor := (hSecond.integrable (by norm_num)).abs.const_mul (1/2:ℝ)
  have hSec : Integrable (H*D) μ :=
    hSecMajor.mono' (hHm.mul hD.aestronglyMeasurable)
      (hDom.mono fun w hw => by rwa [Real.norm_eq_abs])
  have hFirstI := hFirst.integrable (by norm_num)
  have he : err = (B*F)+(H*D) := rfl
  rw [he]
  refine ⟨hFirstI.add hSec,?_⟩
  rw [integral_add' hFirstI hSec]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_div_assoc]
    exact (integral_abs_le_lpNorm _ μ hFirst).trans
      ((lpNorm_real_mul_le hB hF).trans (mul_le_mul_of_nonneg_left hFR lpNorm_nonneg))
  · refine (abs_integral_le_integral_abs.trans (integral_mono_ae hSec.abs hSecMajor hDom)).trans ?_
    rw [integral_const_mul,← show lpNorm (C*((R*R)*D)) 1 μ = ∫ w, |(C*((R*R)*D)) w| ∂μ by
      simpa only [Real.norm_eq_abs] using lpNorm_one_eq_integral_norm hSecond.aestronglyMeasurable]
    have hZ := (lpNorm_real_mul_le (r := 1) hC hRD).trans
      (mul_le_mul_of_nonneg_left hNrm lpNorm_nonneg)
    linarith only [hZ]

/-- The size of a fixed-correlation Taylor remainder scales as
(h^{3/2}) when the driving martingale and its bracket scale as
the square root and the first power of window length. -/
theorem fixedCorrelation_remainder_time_rate
    {h F₂ F₃ Cn Ci n₄ i₄ n₆ i₆ : ℝ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hF₂ : 0 ≤ F₂) (hF₃ : 0 ≤ F₃)
    (hCn : 0 ≤ Cn) (hCi : 0 ≤ Ci)
    (hi₄ : 0 ≤ i₄) (hn₆ : 0 ≤ n₆) (hi₆ : 0 ≤ i₆)
    (hN₄ : n₄ ≤ Cn*Real.sqrt h) (hI₄ : i₄ ≤ Ci*h)
    (hN₆ : n₆ ≤ Cn*Real.sqrt h) (hI₆ : i₆ ≤ Ci*h) :
    F₂*(3*n₄*i₄+i₄^2)/2 + F₃*(n₆+i₆/2)^2*(n₆+i₆)/2 ≤
      (F₂*(3*Cn*Ci+Ci^2)/2 + F₃*(Cn+Ci/2)^2*(Cn+Ci)/2)*h*Real.sqrt h := by
  let r := Real.sqrt h
  have hr : 0 ≤ r := Real.sqrt_nonneg h
  have hs : r^2 = h := Real.sq_sqrt hh
  have hr₁ : r ≤ 1 := Real.sqrt_le_one.mpr hh₁
  have hhR : h ≤ r := by
    rw [← hs,pow_two]
    exact mul_le_of_le_one_right hr hr₁
  have h₁ : 3*n₄*i₄ ≤ 3*(Cn*r)*(Ci*h) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hN₄ (by norm_num)) hI₄ hi₄ (by positivity)
  have h₂ : i₄^2 ≤ Ci^2*h*r := by
    calc
      _ ≤ (Ci*h)^2 := pow_le_pow_left₀ hi₄ hI₄ 2
      _ = Ci^2*h*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhR (by positivity)
  have hS : n₆+i₆/2 ≤ (Cn+Ci/2)*r := by
    have hi := hI₆.trans (mul_le_mul_of_nonneg_left hhR hCi)
    linarith only [hN₆,hi]
  have hT : n₆+i₆ ≤ (Cn+Ci)*r := by
    have hi := hI₆.trans (mul_le_mul_of_nonneg_left hhR hCi)
    linarith only [hN₆,hi]
  have hS₂ := pow_le_pow_left₀ (by positivity : 0 ≤ n₆+i₆/2) hS 2
  have hProd := mul_le_mul hS₂ hT (add_nonneg hn₆ hi₆) (sq_nonneg _)
  calc
    _ ≤ F₂*(3*(Cn*r)*(Ci*h)+Ci^2*h*r)/2 +
        F₃*(((Cn+Ci/2)*r)^2*((Cn+Ci)*r))/2 := by
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hF₂) (by norm_num))
        (by simpa only [mul_assoc] using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hProd hF₃) (by norm_num : (0:ℝ) ≤ 2))
    _ = _ := by
      change _ = _ * h * r
      rw [← hs]
      ring

/-- An order (h^{3/2}) Taylor remainder is dominated by half the
order (h) positive reserve term on a short enough fixed-correlation
window. -/
theorem fixedCorrelation_window_derivative_lower
    (J E : ℝ → ℝ) {C K b : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hb : 0 < b)
    (hE : ∀ h ∈ Ioc 0 b, h*C ≤ E h)
    (hErr : ∀ h ∈ Ioc 0 b, |J h-E h| ≤ K*h*Real.sqrt h) :
    let δ := min b ((C/(2*(K+1)))^2)
    0 < δ ∧ ∀ h ∈ Ioc 0 δ, h*C/2 ≤ J h := by
  intro δ
  have hDen : 0 < 2*(K+1) := by positivity
  have hc : 0 < C/(2*(K+1)) := div_pos hC hDen
  have hδ : 0 < δ := lt_min hb (sq_pos_of_pos hc)
  refine ⟨hδ,fun h hh => ?_⟩
  have hH : h ∈ Ioc 0 b := ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
  have hSmall : Real.sqrt h ≤ C/(2*(K+1)) :=
    Real.sqrt_le_iff.mpr ⟨hc.le,hh.2.trans (min_le_right _ _)⟩
  have hErr' : K*h*Real.sqrt h ≤ h*C/2 := by
    calc
      _ ≤ (K+1)*h*(C/(2*(K+1))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.1.le)
          hSmall (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hh.1.le)
      _ = _ := by field_simp
  have hl : E h - J h ≤ K*h*Real.sqrt h :=
    (show E h - J h ≤ |J h-E h| by rw [← neg_sub]; exact neg_le_abs _).trans (hErr h hH)
  linarith only [hE h hH,hErr',hl]

end DufetelleMath.MathematicalFinance
