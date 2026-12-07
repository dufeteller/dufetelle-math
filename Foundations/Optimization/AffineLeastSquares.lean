import Foundations.Optimization.RationalCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact normal-equation certificates for fitting an affine line to finite observations. -/

open scoped BigOperators

namespace DufetelleMath.Optimization.AffineLeastSquares

variable {I : Type*} [Fintype I]

/-- The sum of squared residuals in a finite affine fit. -/
def loss {R : Type*} [CommRing R] (x y : I → R) (intercept slope : R) : R :=
  ∑ i, (y i - (intercept + slope * x i)) ^ 2

/-- Compute the two normal equations with exact rational arithmetic. -/
def verify (x y : I → ℚ) (intercept slope : ℚ) : Bool :=
  decide ((∑ i, (y i - (intercept + slope * x i))) = 0 ∧
    (∑ i, x i * (y i - (intercept + slope * x i))) = 0)

/-- The increment of the loss is the squared increment of the fitted values
when the original residual is orthogonal to the two affine coordinates. -/
theorem loss_eq_of_normalEquations {R : Type*} [CommRing R] (x y : I → R)
    (intercept slope a b : R)
    (h₀ : (∑ i, (y i - (intercept + slope * x i))) = 0)
    (h₁ : (∑ i, x i * (y i - (intercept + slope * x i))) = 0) :
    loss x y a b = loss x y intercept slope + ∑ i, ((a - intercept) + (b - slope) * x i) ^ 2 := by
  let r (i : I) := y i - (intercept + slope * x i)
  let d (i : I) := (a - intercept) + (b - slope) * x i
  have hcross : (∑ i, r i * d i) = 0 := by
    change (∑ i, (y i - (intercept + slope * x i)) * ((a - intercept) + (b - slope) * x i)) = 0
    calc
      _ = (a - intercept) * (∑ i, (y i - (intercept + slope * x i))) +
          (b - slope) * (∑ i, x i * (y i - (intercept + slope * x i))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h₀, h₁, mul_zero, mul_zero, add_zero]
  calc
    loss x y a b = ∑ i, (r i ^ 2 + d i ^ 2 - 2 * (r i * d i)) := by
      unfold loss
      exact Finset.sum_congr rfl fun i _ => by dsimp [r, d]; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, sub_zero]
      rfl

/-- An accepted rational fit minimizes squared error over all real affine coefficients. -/
theorem verify_sound (x y : I → ℚ) (intercept slope : ℚ) (h : verify x y intercept slope = true)
    (a b : ℝ) :
    loss (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) (intercept : ℝ) (slope : ℝ) ≤
      loss (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) a b := by
  obtain ⟨h₀, h₁⟩ : (∑ i, (y i - (intercept + slope * x i))) = 0 ∧
      (∑ i, x i * (y i - (intercept + slope * x i))) = 0 := of_decide_eq_true h
  have h₀' : (∑ i, ((y i : ℝ) - ((intercept : ℝ) + (slope : ℝ) * (x i : ℝ)))) = 0 := by
    exact_mod_cast h₀
  have h₁' : (∑ i, (x i : ℝ) * ((y i : ℝ) - ((intercept : ℝ) + (slope : ℝ) * (x i : ℝ)))) = 0 := by
    exact_mod_cast h₁
  rw [loss_eq_of_normalEquations _ _ _ _ a b h₀' h₁']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For distinct strikes, the residual norm distinguishes the fitted line
from every other affine line. -/
theorem coefficients_eq_of_loss_le (x y : I → ℝ) (intercept slope a b : ℝ)
    (h₀ : (∑ i, (y i - (intercept + slope * x i))) = 0)
    (h₁ : (∑ i, x i * (y i - (intercept + slope * x i))) = 0)
    {i j : I} (hij : x i ≠ x j) (h : loss x y a b ≤ loss x y intercept slope) :
    a = intercept ∧ b = slope := by
  let d (k : I) := (a - intercept) + (b - slope) * x k
  have hsum : (∑ k, d k ^ 2) ≤ 0 := by
    rw [loss_eq_of_normalEquations x y intercept slope a b h₀ h₁] at h
    linarith
  have hd (k : I) : d k = 0 := by
    have hb : (d k) ^ 2 ≤ ∑ t, (d t) ^ 2 :=
      Finset.single_le_sum (fun t _ => sq_nonneg (d t)) (Finset.mem_univ k)
    nlinarith [hb.trans hsum]
  have he : (b - slope) * (x i - x j) = 0 := by
    have hi := hd i
    have hj := hd j
    dsimp [d] at hi hj
    rw [mul_sub]
    linarith
  have hb : b = slope := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hij))
  refine ⟨?_, hb⟩
  simpa [d, hb, sub_eq_zero] using hd i

end DufetelleMath.Optimization.AffineLeastSquares
