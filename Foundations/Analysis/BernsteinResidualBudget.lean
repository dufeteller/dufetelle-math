import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic

/-! Exact Bernstein coefficients and the uniform residual certificate on a time band. -/

open scoped unitInterval

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The binomial ratios for the exact elevation of one power monomial to
degree `n`, evaluated in the Bernstein basis on the unit interval. -/
theorem sum_choose_ratio_mul_bernstein {n j : ℕ} (hj : j ≤ n) (x : I) :
    (∑ i ∈ Finset.range (n+1), ((i.choose j:ℝ)/(n.choose j:ℝ))*bernstein n i x) = (x:ℝ)^j := by
  let term := fun i => ((i.choose j:ℝ)/(n.choose j:ℝ))*bernstein n i x
  have hN : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hPrefix : (∑ i ∈ Finset.range j, term i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [term,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi),Nat.cast_zero,zero_div,zero_mul]
  have hShift (i : ℕ) : term (j+i) = (x:ℝ)^j*bernstein (n-j) i x := by
    have hChoose : ((n.choose (j+i):ℕ):ℝ)*((j+i).choose j:ℝ) =
        (n.choose j:ℝ)*((n-j).choose i:ℝ) := by
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n := n) (k := j+i) (s := j) (Nat.le_add_right j i)))
    simp only [term,bernstein_apply,pow_add,show n-(j+i) = n-j-i by omega]
    have hRatio : ((j+i).choose j:ℝ)/(n.choose j:ℝ)*(n.choose (j+i):ℝ) =
        ((n-j).choose i:ℝ) := by
      field_simp [hN]
      nlinarith only [hChoose]
    calc
      _ = (((j+i).choose j:ℝ)/(n.choose j:ℝ)*(n.choose (j+i):ℝ))*
          ((x:ℝ)^j*(x:ℝ)^i)*(1-(x:ℝ))^(n-j-i) := by ring
      _ = _ := by rw [hRatio]; ring
  change (∑ i ∈ Finset.range (n+1), term i) = _
  have hIndex : n+1 = j+(n-j+1) := by omega
  rw [hIndex,Finset.sum_range_add,hPrefix,zero_add]
  calc
    _ = ∑ i ∈ Finset.range (n-j+1), (x:ℝ)^j*bernstein (n-j) i x := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Nat.add_comm i j] using hShift i
    _ = _ := by
      rw [← Finset.mul_sum,← Fin.sum_univ_eq_sum_range,bernstein.probability,mul_one]

/-- Exact power-to-Bernstein coefficients over a scalar field. -/
noncomputable def bernsteinPowerCoefficients {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (c : Fin (n+1) → E) (i : Fin (n+1)) : E :=
  ∑ j, ((i.val.choose j.val:ℝ)/(n.choose j.val:ℝ)) • c j

/-- The Bernstein polynomial and the input power polynomial agree. -/
theorem sum_bernsteinPowerCoefficients_eq
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (c : Fin (n+1) → E) (x : I) :
    (∑ i : Fin (n+1), bernstein n i.val x • bernsteinPowerCoefficients n c i) =
      ∑ j : Fin (n+1), (x:ℝ)^j.val • c j := by
  simp only [bernsteinPowerCoefficients,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [mul_comm (bernstein n _ x)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    ((i.choose j.val:ℝ)/(n.choose j.val:ℝ))*bernstein n i x)]
  exact sum_choose_ratio_mul_bernstein (Nat.le_of_lt_succ j.isLt) x

/-- A uniform upper bound on the Bernstein coefficients certifies the
norm of the residual at every time, also for complex-valued coefficients. -/
theorem norm_power_sum_le_of_bernsteinPowerCoefficients
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (c : Fin (n+1) → E) {B : ℝ}
    (hB : ∀ i, ‖bernsteinPowerCoefficients n c i‖ ≤ B) (x : I) :
    ‖∑ j : Fin (n+1), (x:ℝ)^j.val • c j‖ ≤ B := by
  rw [← sum_bernsteinPowerCoefficients_eq]
  calc
    _ ≤ ∑ i : Fin (n+1), ‖bernstein n i.val x • bernsteinPowerCoefficients n c i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (n+1), bernstein n i.val x * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_of_nonneg bernstein_nonneg]
      exact mul_le_mul_of_nonneg_left (hB i) bernstein_nonneg
    _ = B := by rw [← Finset.sum_mul,bernstein.probability,one_mul]

/-- Computable rational power-to-Bernstein conversion. -/
def rationalBernsteinCoefficients (n : ℕ) (c : Fin (n+1) → ℚ) (i : Fin (n+1)) : ℚ :=
  ∑ j, ((i.val.choose j.val:ℚ)/(n.choose j.val:ℚ))*c j

theorem cast_rationalBernsteinCoefficients (n : ℕ) (c : Fin (n+1) → ℚ) (i : Fin (n+1)) :
    (rationalBernsteinCoefficients n c i:ℝ) = bernsteinPowerCoefficients n (fun j => (c j:ℝ)) i := by
  simp only [rationalBernsteinCoefficients,bernsteinPowerCoefficients,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,smul_eq_mul]

/-- The exact finite rational residual test from the Bernstein coefficients. -/
def checkRationalBernsteinBound (n : ℕ) (c : Fin (n+1) → ℚ) (B : ℚ) : Bool :=
  decide (∀ i, |rationalBernsteinCoefficients n c i| ≤ B)

/-- An accepted rational bound controls the polynomial at every time
in the unit interval. -/
theorem checkRationalBernsteinBound_sound (n : ℕ) (c : Fin (n+1) → ℚ) (B : ℚ)
    (hCheck : checkRationalBernsteinBound n c B = true) (x : I) :
    |∑ j : Fin (n+1), (c j:ℝ)*(x:ℝ)^j.val| ≤ (B:ℝ) := by
  have h := of_decide_eq_true hCheck
  have hB (i : Fin (n+1)) : ‖bernsteinPowerCoefficients n (fun j => (c j:ℝ)) i‖ ≤ (B:ℝ) := by
    rw [Real.norm_eq_abs,← cast_rationalBernsteinCoefficients]
    exact_mod_cast h i
  simpa only [Real.norm_eq_abs,smul_eq_mul,mul_comm] using
    norm_power_sum_le_of_bernsteinPowerCoefficients n (fun j => (c j:ℝ)) hB x

end DufetelleMath.Analysis
