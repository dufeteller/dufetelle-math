import Foundations.Analysis.FejerPointwisePayoff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Finite characteristic expectations of the Fejér means. -/

open AddCircle Filter MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.Analysis

variable {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
private theorem fourier_sub_eval (n : ℤ) (x y : AddCircle T) :
    fourier n (x-y) = fourier n x*fourier (-n) y := by
  rw [fourier_apply,zsmul_sub,sub_eq_add_neg,toCircle_add,Circle.coe_mul,
    ← neg_smul,← fourier_apply,← fourier_apply]

private theorem integral_fourier_shifted_payoff (n : ℤ) (x : AddCircle T) (f : AddCircle T → ℂ) :
    (∫ u, fourier n u*f (x-u) ∂haarAddCircle) = fourier n x*fourierCoeff f n := by
  let g (v : AddCircle T) := (fourier n (x-v))*f v
  have h : (∫ u, g (x-u) ∂haarAddCircle) = ∫ u, g u ∂haarAddCircle :=
    integral_sub_left_eq_self g haarAddCircle x
  have hShift (u : AddCircle T) : g (x-u) = fourier n u*f (x-u) := by
    dsimp only [g]
    rw [sub_sub_cancel]
  calc
    _ = ∫ u, g (x-u) ∂haarAddCircle := integral_congr_ae (ae_of_all _ fun u => (hShift u).symm)
    _ = ∫ u, g u ∂haarAddCircle := h
    _ = ∫ u, fourier n x*(fourier (-n) u*f u) ∂haarAddCircle := by
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [g]
      rw [fourier_sub_eval,mul_assoc]
    _ = _ := integral_const_mul _ _

/-- The positive Fejér mean is a finite sum of translated Fourier modes.
The pair index implements the triangular frequency weights directly. -/
theorem addCircleFejerMean_eq_fourier_pair_sum (N : ℕ) {f : AddCircle T → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (x : AddCircle T) :
    addCircleFejerMean N f x =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        fourierCoeff f ((k : ℤ)-(l : ℤ))*fourier ((k : ℤ)-(l : ℤ)) x)/(N : ℂ) := by
  let G (k l : ℕ) (u : AddCircle T) := fourier ((k : ℤ)-(l : ℤ)) u*f (x-u)
  have hGi (k l : ℕ) : Integrable (G k l) haarAddCircle := by
    refine (integrable_const B).mono'
      (((fourier _).continuous.measurable).mul (hf.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    dsimp only [G]
    rw [norm_mul,show ‖fourier ((k : ℤ)-(l : ℤ)) u‖ = 1 from Circle.norm_coe _,one_mul]
    exact hB _
  have hExp (u : AddCircle T) :
      addCircleFejerKernel N u • f (x-u) = (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, G k l u)/(N : ℂ) := by
    change (addCircleFejerKernel N u : ℂ)*f (x-u) = _
    rw [ofReal_addCircleFejerKernel_eq_pair_sum,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_mul ..
  calc
    _ = ∫ u, (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, G k l u)/(N : ℂ) ∂haarAddCircle :=
      integral_congr_ae (ae_of_all _ hExp)
    _ = (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, ∫ u, G k l u ∂haarAddCircle)/(N : ℂ) := by
      rw [integral_div,integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hGi k l)]
      simp_rw [integral_finsetSum _ (fun l _ => hGi _ l)]
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      exact (integral_fourier_shifted_payoff _ x f).trans (mul_comm _ _)

/-- A Fejér payoff expectation uses only a finite number of characteristic
expectations of the pricing measure. -/
theorem integral_addCircleFejerMean_eq_characteristic (μ : Measure (AddCircle T)) [IsFiniteMeasure μ]
    (N : ℕ) {f : AddCircle T → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    (∫ u, addCircleFejerMean N f u ∂μ) =
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        fourierCoeff f ((k : ℤ)-(l : ℤ))*(∫ u, fourier ((k : ℤ)-(l : ℤ)) u ∂μ))/(N : ℂ) := by
  have hI (n : ℤ) : Integrable (fun u : AddCircle T => fourierCoeff f n*fourier n u) μ :=
    (((fourier n).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [addCircleFejerMean_eq_fourier_pair_sum N hf hB]
  rw [integral_div,integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hI _)]
  simp_rw [integral_finsetSum _ (fun l _ => hI _),integral_const_mul]

end DufetelleMath.Analysis
