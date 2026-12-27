/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! The polynomial–exponential moment tree of a homogeneous exp–OU factor. -/

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A weight in the exp–OU moment tree is a polynomial times
an integer power of the square root of the variance. -/
structure ExpOUMomentWeight where
  polynomial : Polynomial ℝ
  exponentIndex : ℕ

namespace ExpOUMomentWeight

noncomputable def value (w : ExpOUMomentWeight) (γ y : ℝ) : ℝ :=
  w.polynomial.eval y * Real.exp (γ * w.exponentIndex / 2 * y)

/-- Differentiation changes the polynomial while retaining the
exponent index. -/
noncomputable def dx (w : ExpOUMomentWeight) (γ : ℝ) : ExpOUMomentWeight :=
  ⟨w.polynomial.derivative + C (γ * w.exponentIndex / 2) * w.polynomial,w.exponentIndex⟩

theorem hasDerivAt_value (w : ExpOUMomentWeight) (γ y : ℝ) :
    HasDerivAt (w.value γ) ((w.dx γ).value γ y) y := by
  let a := γ * w.exponentIndex / 2
  have hExp : HasDerivAt (fun x : ℝ => Real.exp (a*x)) (Real.exp (a*y)*a) y := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id y).const_mul a).exp)
  have h := (w.polynomial.hasDerivAt y).mul hExp
  have he : (w.dx γ).value γ y =
      w.polynomial.derivative.eval y * Real.exp (a*y) +
        w.polynomial.eval y*(Real.exp (a*y)*a) := by
    simp only [value,dx,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,a]
    ring
  rw [he]
  exact h

theorem deriv_value (w : ExpOUMomentWeight) (γ : ℝ) :
    deriv (w.value γ) = (w.dx γ).value γ := funext fun y => (w.hasDerivAt_value γ y).deriv

/-- The three branches of the autonomous moment identity (48.4). -/
inductive Operator where
  | generator | cross | variance
  deriving DecidableEq

/-- Closed polynomial–exponential expressions for the three
branches when the factor drift is κ(θ−y). -/
noncomputable def applyOperator (γ κ θ σ ρ : ℝ)
    (op : Operator) (w : ExpOUMomentWeight) : ExpOUMomentWeight :=
  match op with
  | .generator =>
      ⟨C κ * (C θ-X) * (w.dx γ).polynomial +
        C (σ^2/2) * ((w.dx γ).dx γ).polynomial,w.exponentIndex⟩
  | .cross => ⟨C (ρ*σ)*(w.dx γ).polynomial,w.exponentIndex+1⟩
  | .variance => ⟨w.polynomial,w.exponentIndex+2⟩

theorem value_applyOperator_generator (γ κ θ σ ρ : ℝ) (w : ExpOUMomentWeight) (y : ℝ) :
    (applyOperator γ κ θ σ ρ .generator w).value γ y =
      κ*(θ-y)*deriv (w.value γ) y + σ^2/2*deriv (deriv (w.value γ)) y := by
  rw [w.deriv_value,(w.dx γ).deriv_value]
  simp only [applyOperator,value,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C,Polynomial.eval_X,dx]
  ring

theorem value_applyOperator_cross (γ κ θ σ ρ : ℝ) (w : ExpOUMomentWeight) (y : ℝ) :
    (applyOperator γ κ θ σ ρ .cross w).value γ y =
      ρ*σ*Real.exp (γ*y/2)*deriv (w.value γ) y := by
  rw [w.deriv_value]
  simp only [applyOperator, value, Polynomial.eval_mul, Polynomial.eval_C, dx,
    Nat.cast_add, Nat.cast_one]
  rw [show γ*((w.exponentIndex : ℝ)+1)/2*y =
    γ*y/2 + γ*(w.exponentIndex : ℝ)/2*y by ring, Real.exp_add]
  ring

theorem value_applyOperator_variance (γ κ θ σ ρ : ℝ) (w : ExpOUMomentWeight) (y : ℝ) :
    (applyOperator γ κ θ σ ρ .variance w).value γ y = Real.exp (γ*y)*w.value γ y := by
  simp only [applyOperator,value,Nat.cast_add,Nat.cast_ofNat]
  rw [show γ*((w.exponentIndex : ℝ)+2)/2*y =
    γ*y + γ*(w.exponentIndex : ℝ)/2*y by ring,Real.exp_add]
  ring

theorem natDegree_dx_le (w : ExpOUMomentWeight) (γ : ℝ) :
    (w.dx γ).polynomial.natDegree ≤ w.polynomial.natDegree := by
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _))
    ((Polynomial.natDegree_mul_le).trans (by simp))

theorem applyOperator_complexity (γ κ θ σ ρ : ℝ) (op : Operator) (w : ExpOUMomentWeight) :
    (applyOperator γ κ θ σ ρ op w).polynomial.natDegree ≤ w.polynomial.natDegree+1 ∧
      (applyOperator γ κ θ σ ρ op w).exponentIndex ≤ w.exponentIndex+2 := by
  have hD := w.natDegree_dx_le γ
  have hDD := ((w.dx γ).natDegree_dx_le γ).trans hD
  have hAx : (C θ-X).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  cases op
  · refine ⟨?_,by simp [applyOperator]⟩
    apply (Polynomial.natDegree_add_le _ _).trans
    refine max_le ?_ ?_
    · have hca : (C κ * (C θ-X)).natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans
        (by simpa using hAx)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact (Polynomial.natDegree_mul_le (p := C (σ^2/2))
        (q := ((w.dx γ).dx γ).polynomial)).trans
        (by simpa only [Polynomial.natDegree_C,zero_add] using hDD.trans (Nat.le_succ _))
  · refine ⟨?_,by simp [applyOperator]⟩
    change (C (ρ*σ)*(w.dx γ).polynomial).natDegree ≤ _
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using hD.trans (Nat.le_succ _))
  · simp [applyOperator]

/-- All words at the specified depth, retaining repetitions before
identification of dependencies. -/
noncomputable def treeLevel (γ κ θ σ ρ : ℝ) : ℕ → List ExpOUMomentWeight
  | 0 => [⟨1,0⟩,⟨1,2⟩]
  | n+1 => (treeLevel γ κ θ σ ρ n).flatMap (fun w =>
      [applyOperator γ κ θ σ ρ .generator w, applyOperator γ κ θ σ ρ .cross w,
        applyOperator γ κ θ σ ρ .variance w])

theorem length_treeLevel (γ κ θ σ ρ : ℝ) (n : ℕ) :
    (treeLevel γ κ θ σ ρ n).length = 2*3^n := by
  induction n with
  | zero => simp [treeLevel]
  | succ n ih =>
    rw [treeLevel,List.length_flatMap]
    simp [ih,pow_succ,mul_assoc]

/-- The total budget through depth N+1 is the count in (48.4). -/
theorem length_treeThrough_next (γ κ θ σ ρ : ℝ) (N : ℕ) :
    ((List.range (N+2)).flatMap (treeLevel γ κ θ σ ρ)).length =
      2 * ∑ k ∈ Finset.range (N+2), 3^k := by
  rw [List.length_flatMap]
  simp only [length_treeLevel]
  rw [List.sum_map_mul_left]
  congr 1

/-- Each branch changes the polynomial degree by at most one and
the loading index by at most two. -/
theorem treeLevel_complexity (γ κ θ σ ρ : ℝ) (n : ℕ)
    (w : ExpOUMomentWeight) (hw : w ∈ treeLevel γ κ θ σ ρ n) :
    w.polynomial.natDegree ≤ n ∧ w.exponentIndex ≤ 2*(n+1) := by
  induction n generalizing w with
  | zero =>
    simp only [treeLevel,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> simp
  | succ n ih =>
    rw [treeLevel,List.mem_flatMap] at hw
    obtain ⟨v,hv,hw⟩ := hw
    have hBound (op : Operator) :
        (applyOperator γ κ θ σ ρ op v).polynomial.natDegree ≤ n+1 ∧
        (applyOperator γ κ θ σ ρ op v).exponentIndex ≤ 2*(n+2) := by
      obtain ⟨hp,hi⟩ := ih v hv
      obtain ⟨hp',hi'⟩ := applyOperator_complexity γ κ θ σ ρ op v
      exact ⟨by omega,by omega⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hBound .generator
    · exact hBound .cross
    · exact hBound .variance

/-- A polynomial is bounded by a linear exponential with an explicit
coefficient sum, independently of the sign of the argument. -/
theorem abs_eval_le_exp_abs (P : Polynomial ℝ) (y : ℝ) :
    |P.eval y| ≤ (∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i| *(i.factorial:ℝ)) * Real.exp |y| := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (div_le_iff₀ (show 0 < (i.factorial:ℝ) from by exact_mod_cast Nat.factorial_pos i)).mp
    (Real.pow_div_factorial_le_exp |y| (abs_nonneg _) i) |>.trans_eq (mul_comm _ _)

/-- Every fixed tree weight and every integral power of its absolute
value satisfy any positive Gaussian moment envelope. -/
theorem exists_abs_value_pow_le_exp_sq
    (w : ExpOUMomentWeight) (γ : ℝ) (q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |w.value γ y|^q ≤ M*Real.exp (c*y^2) := by
  let P := w.polynomial^q
  let C₀ := ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i| *(i.factorial:ℝ)
  let a := (q : ℝ)*γ*w.exponentIndex/2
  let A := 1+|a|
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀*Real.exp (A^2/(4*c)),by positivity,fun y => ?_⟩
  have hP : |w.polynomial.eval y|^q ≤ C₀*Real.exp |y| := by
    simpa only [C₀,P,Polynomial.eval_pow,abs_pow] using abs_eval_le_exp_abs P y
  have hExp : a*y ≤ |a| *|y| := by
    simpa only [abs_mul] using le_abs_self (a*y)
  have hYoung₀ : (A*|y|-c*y^2)*(4*c) ≤ A^2 := by
    rw [← sq_abs y]
    nlinarith only [sq_nonneg (2*c*|y|-A)]
  have hY := (le_div_iff₀ (show 0 < 4*c from by positivity)).2 hYoung₀
  have hYoung : |y|+a*y ≤ A^2/(4*c)+c*y^2 := by
    dsimp only [A] at hY
    linarith only [hExp,hY]
  rw [value,abs_mul,abs_of_pos (Real.exp_pos _),mul_pow,← Real.exp_nat_mul]
  rw [show (q:ℝ)*(γ*w.exponentIndex/2*y) = a*y by dsimp only [a]; ring]
  refine (mul_le_mul_of_nonneg_right hP (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hYoung) hC₀

/-- A Gaussian factor moment gives all fixed-order moments of a tree
weight, with a bound proportional to the original Gaussian budget. -/
theorem integrable_value_pow_and_budget_of_exp_sq
    (w : ExpOUMomentWeight) (γ : ℝ) (q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : Measure ℝ,
      Integrable (fun y => Real.exp (c*y^2)) μ →
      Integrable (fun y => |w.value γ y|^q) μ ∧
      (∫ y, |w.value γ y|^q ∂μ) ≤ M * ∫ y, Real.exp (c*y^2) ∂μ := by
  obtain ⟨M,hM,hA⟩ := exists_abs_value_pow_le_exp_sq w γ q hc
  refine ⟨M,hM,fun μ h => ?_⟩
  have hCont : Continuous (fun y => |w.value γ y|^q) := by
    unfold value
    fun_prop
  have hI := h.const_mul M
  have hPow : Integrable (fun y => |w.value γ y|^q) μ := by
    apply hI.mono' hCont.aestronglyMeasurable
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs,abs_pow,abs_abs] using hA y
  exact ⟨hPow,(integral_mono_ae hPow hI (ae_of_all _ hA)).trans_eq (integral_const_mul _ _)⟩

/-- The same Gaussian envelope for the continuous factor path
supremum bounds the moment uniformly over the whole path. -/
theorem expOUWeight_path_envelope
    {I : Type*} [TopologicalSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)]
    (w : ExpOUMomentWeight) (γ : ℝ) (q : ℕ) {c : ℝ} (hc : 0 < c)
    (μ : Measure C(I,ℝ)) (h : Integrable (fun y => Real.exp (c*‖y‖^2)) μ) :
    ∃ D : C(I,ℝ) → ℝ, Integrable D μ ∧ ∀ y t, |w.value γ (y t)|^q ≤ D y := by
  obtain ⟨M,hM,hB⟩ := exists_abs_value_pow_le_exp_sq w γ q hc
  refine ⟨fun y => M * Real.exp (c*‖y‖^2),h.const_mul M,fun y t => ?_⟩
  refine (hB (y t)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
  rw [← sq_abs (y t)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (y.norm_coe_le_norm t) 2) hc.le

end ExpOUMomentWeight
end DufetelleMath.MathematicalFinance
