import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! Centered differences and fourth-order extrapolation on one analytic
line, with the geometric tail of the odd coefficients. -/

open Finset

set_option autoImplicit false
set_option maxRecDepth 1024

namespace DufetelleMath.Analysis

/-- A centered difference of an absolutely convergent power series
selects its odd coefficients and divides by the step. -/
theorem hasSum_centered_powerSeries {a : ℕ → ℂ} {w Fp Fm : ℂ} (hw : w ≠ 0)
    (hp : HasSum (fun n => a n*w^n) Fp) (hm : HasSum (fun n => a n*(-w)^n) Fm) :
    HasSum (fun n : ℕ => a (2*n+1)*w^(2*n)) ((Fp-Fm)/(2*w)) := by
  have hh := ((hp.sub hm).div_const (2*w))
  have h := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hh
  dsimp only [Function.comp_def,Nat.divModEquiv_symm_apply] at h
  refine h.prod_fiberwise fun n => ?_
  convert hasSum_fintype (_ : Fin 2 → ℂ) using 1
  rw [Fin.sum_univ_two]
  have hEven : (-w)^(n*2) = w^(n*2) := by
    rw [Nat.mul_comm n 2,pow_mul,pow_mul,neg_sq]
  have hOdd : (-w)^(n*2+1) = -(w^(n*2+1)) := by
    rw [pow_succ,pow_succ,hEven,mul_neg]
  simp only [Nat.divModEquiv_symm_apply,Fin.val_zero,Fin.val_one,add_zero]
  rw [hEven,hOdd,pow_succ,Nat.mul_comm n 2]
  field_simp [hw]
  ring

/-- Omitting the two leading odd coefficients gives the analytic
geometric bias estimate for one centered difference. -/
theorem norm_centered_powerSeries_sub_cubic_le
    {a : ℕ → ℂ} {M r w : ℝ} (hw : 0 < w) (hwr : w < r)
    (hA : ∀ n, ‖a n‖ ≤ M/r^n) {Fp Fm : ℂ}
    (hp : HasSum (fun n => a n*(w:ℂ)^n) Fp) (hm : HasSum (fun n => a n*(-(w:ℂ))^n) Fm) :
    ‖(Fp-Fm)/(2*(w:ℂ))-(a 1+a 3*(w:ℂ)^2)‖ ≤
      M/r*(w/r)^4/(1-(w/r)^2) := by
  let f := fun n : ℕ => a (2*n+1)*(w:ℂ)^(2*n)
  let g := fun n : ℕ => (M/r*(w/r)^4)*((w/r)^2)^n
  have hr := hw.trans hwr
  have hCast : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hf : HasSum f ((Fp-Fm)/(2*(w:ℂ))) := hasSum_centered_powerSeries hCast hp hm
  have hSum := hf.summable.sum_add_tsum_nat_add 2
  rw [hf.tsum_eq,Finset.sum_range_succ,Finset.sum_range_one] at hSum
  simp only [f,Nat.mul_zero,Nat.zero_add,pow_zero,mul_one] at hSum
  rw [← hSum,add_sub_cancel_left]
  have hRatio : (w/r)^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ((div_lt_one hr).2 hwr)
      (by positivity : 0 ≤ w/r) (by norm_num : (2:ℕ) ≠ 0)
  have hg : Summable g := (summable_geometric_of_lt_one (sq_nonneg _) hRatio).mul_left _
  have hMajor (n : ℕ) : ‖f (n+2)‖ ≤ g n := by
    dsimp only [f,g]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hw.le]
    have hn := mul_le_mul_of_nonneg_right (hA (2*(n+2)+1))
      (show 0 ≤ w^(2*(n+2)) by positivity)
    refine hn.trans_eq ?_
    have he (k : ℕ) : M/r^(k+1)*w^k = M/r*(w/r)^k := by
      rw [pow_succ,div_pow]
      field_simp [hr.ne']
    rw [he,pow_mul (w/r),pow_add,pow_two ((w/r)^2),← pow_mul]
    ring
  have hs : Summable (fun n => ‖f (n+2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hMajor hg
  refine (norm_tsum_le_tsum_norm hs).trans ((Summable.tsum_le_tsum hMajor hs hg).trans_eq ?_)
  dsimp only [g]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg _) hRatio]
  rfl

/-- Two centered differences at dyadically related steps cancel the cubic
coefficient. The remaining analytic bias is fourth order. -/
theorem norm_richardson_centered_powerSeries_le
    (F : ℂ → ℂ) {a : ℕ → ℂ} {M r w : ℝ} (hw : 0 < w) (hwr : 2*w < r)
    (hA : ∀ n, ‖a n‖ ≤ M/r^n)
    (hF : ∀ z, ‖z‖ < r → HasSum (fun n => a n*z^n) (F z)) :
    let D := fun v : ℝ => (F (v:ℂ)-F (-(v:ℂ)))/(2*(v:ℂ))
    ‖(4*D w-D (2*w))/3-a 1‖ ≤
      M/(3*r)*(4*(w/r)^4/(1-(w/r)^2)+(2*w/r)^4/(1-(2*w/r)^2)) := by
  intro D
  let E := fun v : ℝ => D v-(a 1+a 3*(v:ℂ)^2)
  have he (v : ℝ) (hv : 0 < v) (hvr : v < r) :
      ‖E v‖ ≤ M/r*(v/r)^4/(1-(v/r)^2) := by
    have hV : ‖(v:ℂ)‖ < r := by simpa only [Complex.norm_real,Real.norm_of_nonneg hv.le] using hvr
    exact norm_centered_powerSeries_sub_cubic_le hv hvr hA
      (hF _ hV) (hF _ (by simpa only [norm_neg] using hV))
  have hCancel : (4*D w-D (2*w))/3-a 1 = (4*E w-E (2*w))/3 := by
    dsimp only [E]
    push_cast
    ring
  rw [hCancel,norm_div]
  have h₃ : ‖(3:ℂ)‖ = 3 := by norm_num
  have h₄ : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h₃]
  have hBox : ‖4*E w-E (2*w)‖ ≤ 4*‖E w‖+‖E (2*w)‖ := by
    simpa only [norm_mul,h₄] using (norm_sub_le (4*E w) (E (2*w)))
  calc
    _ ≤ (4*‖E w‖+‖E (2*w)‖)/3 := div_le_div_of_nonneg_right hBox (by norm_num)
    _ ≤ (4*(M/r*(w/r)^4/(1-(w/r)^2))+(M/r*(2*w/r)^4/(1-(2*w/r)^2)))/3 := by
      exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (he w hw (by linarith only [hw,hwr])) (by norm_num))
          (he (2*w) (by positivity) hwr)) (by norm_num)
    _ = _ := by ring

end DufetelleMath.Analysis
