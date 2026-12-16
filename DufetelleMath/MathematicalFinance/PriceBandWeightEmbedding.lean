import DufetelleMath.MathematicalFinance.NoncompactUniformLocalWindow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Global weighted trace bounds from uniformly local price bands. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The supremum on a unit band is at most its mass times the
exponential of the uniform absolute log-density score. -/
theorem priceDensity_le_unitBand_mass_of_log_score
    {Q : ℝ → ℝ} (hPos : ∀ x, 0 < Q x) (hQ : Integrable Q volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hDiff : Differentiable ℝ (fun x => Real.log (Q x)))
    (hScore : ∀ x, |deriv (fun y => Real.log (Q y)) x| ≤ C)
    {k x : ℝ} (hx : x ∈ Ico k (k+1)) :
    Q x ≤ Real.exp C * ∫ y in Ico k (k+1), Q y := by
  have hPt (y : ℝ) (hy : y ∈ Ico k (k+1)) : Q x ≤ Real.exp C * Q y := by
    have hDist : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
    have hLog := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := (univ : Set ℝ)) (f := fun x => Real.log (Q x))
      (fun y _ => hDiff y) (fun y _ => by simpa only [Real.norm_eq_abs] using hScore y)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y) (mem_univ x)
    simp only [Real.norm_eq_abs] at hLog
    have hLip := (le_abs_self _).trans (hLog.trans (by simpa using mul_le_mul_of_nonneg_left hDist hC))
    have he := Real.exp_le_exp.mpr (show Real.log (Q x) ≤ C + Real.log (Q y) by linarith)
    simpa only [Real.exp_log (hPos x), Real.exp_add, Real.exp_log (hPos y)] using he
  have hBound : Q x ≤ ∫ y in Ico k (k+1), Real.exp C * Q y := by
    let s := Ico k (k+1)
    have hM := integral_mono_ae (μ := (volume : Measure ℝ).restrict s) (integrable_const (Q x))
      ((hQ.const_mul (Real.exp C)).mono_measure Measure.restrict_le_self)
      ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ hPt))
    rwa [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico,
      show k+1-k = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hM
  rwa [integral_const_mul] at hBound

/-- A uniform bound on the unweighted band integrals and a finite
price weight with bounded log-score give a global weighted integral. -/
theorem lintegral_priceDensity_mul_le_of_unitBand_bounds
    {S : Type*} [MeasurableSpace S] (μ : Measure S) {price : S → ℝ} (hp : Measurable price)
    (f : S → ℝ≥0∞) {Q : ℝ → ℝ} (hPos : ∀ x, 0 < Q x) (hQ : Integrable Q volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hDiff : Differentiable ℝ (fun x => Real.log (Q x)))
    (hScore : ∀ x, |deriv (fun y => Real.log (Q y)) x| ≤ C)
    {M : ℝ≥0∞} (hM : ∀ k : ℤ, (∫⁻ x in price ⁻¹' Ico (k : ℝ) ((k : ℝ)+1), f x ∂μ) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (Q (price x)) * f x ∂μ) ≤
      ENNReal.ofReal (Real.exp C * ∫ y, Q y) * M := by
  let s := fun k : ℤ => price ⁻¹' Ico (k : ℝ) ((k : ℝ)+1)
  let b := fun k : ℤ => Ico (k : ℝ) ((k : ℝ)+1)
  let A := fun k : ℤ => ENNReal.ofReal (Real.exp C * ∫ y in b k, Q y)
  have hCover : ⋃ k : ℤ, s k = univ := by
    ext x
    refine ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ?_⟩
    exact ⟨⌊price x⌋,Int.floor_le _,Int.lt_floor_add_one _⟩
  have hMeas : ∀ k, MeasurableSet (b k) := fun _ => measurableSet_Ico
  have hB : Pairwise (fun k l => Disjoint (b k) (b l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro x hx hy
    have hk : ⌊x⌋ = k := Int.floor_eq_iff.mpr hx
    have hl : ⌊x⌋ = l := Int.floor_eq_iff.mpr hy
    exact hkl (hk.symm.trans hl)
  have hBCover : ⋃ k : ℤ, b k = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨⌊x⌋,Int.floor_le _,Int.lt_floor_add_one _⟩⟩
  have hSum : (∑' k, A k) = ENNReal.ofReal (Real.exp C * ∫ y, Q y) := by
    have hE (k : ℤ) : A k = ENNReal.ofReal (Real.exp C) *
        ∫⁻ y in b k, ENNReal.ofReal (Q y) := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ofReal_integral_eq_lintegral_ofReal (hQ.mono_measure Measure.restrict_le_self) (ae_of_all _ fun y => (hPos y).le)]
    simp_rw [hE]
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hMeas hB, hBCover, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hQ (ae_of_all _ fun y => (hPos y).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    _ = ∫⁻ x in ⋃ k, s k, ENNReal.ofReal (Q (price x)) * f x ∂μ := by
      rw [hCover,Measure.restrict_univ]
    _ ≤ ∑' k, ∫⁻ x in s k, ENNReal.ofReal (Q (price x)) * f x ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k, A k * M := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        _ ≤ ∫⁻ x in s k, A k * f x ∂μ :=
          setLIntegral_mono' (hp (hMeas k)) fun x hx =>
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
              (priceDensity_le_unitBand_mass_of_log_score hPos hQ hC hDiff hScore hx)) zero_le
        _ = A k * ∫⁻ x in s k, f x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ A k * M := mul_le_mul_of_nonneg_left (hM k) zero_le
    _ = _ := by rw [ENNReal.tsum_mul_right, hSum]

/-- Each component of a uniformly local strong trace becomes an
ordinary L² trace after multiplication by the square root of the price
density. The bound applies to any measurable price coordinate. -/
theorem memLp_sqrt_priceDensity_mul_of_unitBand_bounds
    {S : Type*} [MeasurableSpace S] (μ : Measure S) {price : S → ℝ} (hp : Measurable price)
    {f : S → ℝ} (hf : AEStronglyMeasurable f μ)
    {Q : ℝ → ℝ} (hPos : ∀ x, 0 < Q x) (hQ : Integrable Q volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hDiff : Differentiable ℝ (fun x => Real.log (Q x)))
    (hScore : ∀ x, |deriv (fun y => Real.log (Q y)) x| ≤ C)
    {M : ℝ≥0∞} (hFin : M ≠ ∞)
    (hM : ∀ k : ℤ, (∫⁻ x in price ⁻¹' Ico (k : ℝ) ((k : ℝ)+1),
      ENNReal.ofReal (f x ^ 2) ∂μ) ≤ M) :
    MemLp (fun x => Real.sqrt (Q (price x)) * f x) 2 μ := by
  have hCQ : Continuous Q := by
    have hEq : (fun t => Real.exp (Real.log (Q t))) = Q := funext fun t => Real.exp_log (hPos t)
    rw [← hEq]
    exact Real.continuous_exp.comp hDiff.continuous
  have hMeas : AEStronglyMeasurable (fun x => Real.sqrt (Q (price x)) * f x) μ :=
    ((Real.continuous_sqrt.comp hCQ).measurable.comp hp).aestronglyMeasurable.mul hf
  apply (memLp_two_iff_integrable_sq hMeas).mpr
  refine ⟨hMeas.pow 2, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => sq_nonneg (Real.sqrt (Q (price x)) * f x))).mpr ?_⟩
  have hEq (x : S) : ENNReal.ofReal ((Real.sqrt (Q (price x)) * f x)^2) =
      ENNReal.ofReal (Q (price x)) * ENNReal.ofReal (f x ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (hPos _).le, ENNReal.ofReal_mul (hPos _).le]
  simp_rw [hEq]
  exact (lintegral_priceDensity_mul_le_of_unitBand_bounds μ hp (fun x => ENNReal.ofReal (f x ^ 2))
    hPos hQ hC hDiff hScore hM).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin))

end DufetelleMath.MathematicalFinance
