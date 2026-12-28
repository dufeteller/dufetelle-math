/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact cancellation of the calibrated linear price variation in
the observed-shock certificate. -/

open Real
open scoped BigOperators Matrix

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Exact quadratic error for the square root on the positive
leverage chart. -/
theorem smile_sqrt_one_add_exact {x : ℝ} (hx : -1 ≤ x) :
    Real.sqrt (1+x) = 1+x/2-x^2/(2*(1+Real.sqrt (1+x))^2) := by
  let u := Real.sqrt (1+x)
  have hx' : 0 ≤ 1+x := by linarith only [hx]
  have hU : u^2 = 1+x := Real.sq_sqrt hx'
  have hP : 1+u ≠ 0 := by dsimp only [u]; positivity
  change u = 1+x/2-x^2/(2*(1+u)^2)
  rw [show x = u^2-1 by linarith only [hU]]
  field_simp [hP]
  ring

/-- The exact normalized row for calibration or the marked payoff,
with a direct term, a quadratic leverage kernel and a square-root
kernel. -/
noncomputable def observedShockRow {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C t : ι → ℝ) (j : ι) : ℝ :=
  (1+t j)*(a+∑ i ∈ I, (B i*(1+t i)+C i*Real.sqrt (1+t i)))

/-- A physical quote row with the integrated diagonal and
two-time coefficients. -/
noncomputable def adaptiveDiffusionPhysicalRow {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C b : ι → ℝ) (j : ι) : ℝ :=
  b j*(a+∑ i ∈ I, (B i*b i+C i*Real.sqrt (b i)))

/-- The relative quote formula has exactly the printed coefficients
a=A*x_j/d, β_i=B_i*x_i*x_j/d and γ_i=C_i*√x_i*x_j/d. -/
theorem adaptiveDiffusionPhysicalRow_relative {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C x t : ι → ℝ) (j : ι) {d : ℝ} (hd : 0 < d)
    (hx : ∀ i ∈ I, 0 ≤ x i) :
    adaptiveDiffusionPhysicalRow I a B C (fun i => x i*(1+t i)) j/d =
      observedShockRow I (a*x j/d) (fun i => B i*x i*x j/d)
        (fun i => C i*Real.sqrt (x i)*x j/d) t j := by
  unfold adaptiveDiffusionPhysicalRow observedShockRow
  have hK (i : ι) (hi : i ∈ I) :
      (B i*x i*x j/d)*(1+t i)+(C i*Real.sqrt (x i)*x j/d)*Real.sqrt (1+t i) =
        (B i*(x i*(1+t i))+C i*Real.sqrt (x i*(1+t i)))*(x j/d) := by
    rw [Real.sqrt_mul (hx i hi)]
    ring
  rw [Finset.sum_congr (rfl : I = I) hK,← Finset.sum_mul]
  dsimp only
  field_simp [hd.ne']

/-- Subtract the normalized reference row and rationalize the
square-root increment. The resulting equation is the one used for
both shock radius bounds. -/
theorem observedShock_normalizedRow_eq_relative {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C t : ι → ℝ) (j : ι)
    (ha : a+∑ i ∈ I, (B i+C i) = 1) (ht : ∀ i ∈ I, -1 ≤ t i) :
    observedShockRow I a B C t j-1 =
      t j+(1+t j)*(∑ i ∈ I, (B i+C i/(1+Real.sqrt (1+t i)))*t i) := by
  have hTerm (i : ι) (hi : i ∈ I) :
      B i*(1+t i)+C i*Real.sqrt (1+t i) =
        (B i+C i)+(B i+C i/(1+Real.sqrt (1+t i)))*t i := by
    let u := Real.sqrt (1+t i)
    have hu : 1+u ≠ 0 := by dsimp only [u]; positivity
    have hu' : u^2 = 1+t i := Real.sq_sqrt (by linarith only [ht i hi])
    have he : u = 1+t i/(1+u) := by
      have h : u-1 = t i/(1+u) := (eq_div_iff hu).2 (by nlinarith only [hu'])
      linarith only [h]
    change B i*(1+t i)+C i*u = _
    calc
      _ = B i*(1+t i)+C i*(1+t i/(1+u)) := congrArg (fun z => B i*(1+t i)+C i*z) he
      _ = _ := by ring
  unfold observedShockRow
  rw [Finset.sum_congr (rfl : I = I) hTerm,Finset.sum_add_distrib,← add_assoc,ha]
  ring

/-- The linear row in relative leverage coordinates. -/
noncomputable def observedShockLinearRow {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C t : ι → ℝ) (j : ι) : ℝ :=
  (a+∑ i ∈ I, (B i+C i))*t j+∑ i ∈ I, (B i+C i/2)*t i

/-- The linear part of a quote or payoff row is its actual first
directional derivative in relative leverage coordinates. -/
theorem observedShockRow_hasDerivAt_zero {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C t : ι → ℝ) (j : ι) :
    HasDerivAt (fun z => observedShockRow I a B C (fun i => z*t i) j)
      (observedShockLinearRow I a B C t j) 0 := by
  have hLinear (i : ι) : HasDerivAt (fun z => 1+z*t i) (t i) 0 := by
    convert HasDerivAt.const_add 1 ((hasDerivAt_id (0:ℝ)).mul_const (t i)) using 1 <;> simp
  have hTerm (i : ι) :
      HasDerivAt (fun z => B i*(1+z*t i)+C i*Real.sqrt (1+z*t i))
        ((B i+C i/2)*t i) 0 := by
    have hs := (hLinear i).sqrt (by norm_num)
    have h := ((hLinear i).const_mul (B i)).add (hs.const_mul (C i))
    convert h using 1
    norm_num
    ring
  have hSum := HasDerivAt.fun_sum (u := I) fun i _ => hTerm i
  have h := (hLinear j).mul (HasDerivAt.const_add a hSum)
  convert h using 1
  · rfl
  · unfold observedShockLinearRow
    simp only [zero_mul,add_zero,sqrt_one,mul_one,one_mul]
    ring

/-- The normalized market Jacobian, with the diagonal identity term
and the linearized two-time kernels on the prescribed cells. -/
noncomputable def observedShockJacobian {ι : Type*} [DecidableEq ι]
    (I : ι → Finset ι) (B C : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j i => (if j = i then 1 else 0)+
    if i ∈ I j then B j i+C j i/2 else 0

/-- When each base market row is normalized to one, its first
variation is matrix multiplication by the stated Jacobian. -/
theorem observedShockLinearRows_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι → Finset ι) (a t : ι → ℝ) (B C : ι → ι → ℝ)
    (ha : ∀ j, a j+∑ i ∈ I j, (B j i+C j i) = 1) :
    (fun j => observedShockLinearRow (I j) (a j) (B j) (C j) t j) =
      observedShockJacobian I B C *ᵥ t := by
  funext j
  rw [observedShockLinearRow,ha j,one_mul]
  simp only [observedShockJacobian,Matrix.mulVec,Matrix.of_apply,
    dotProduct,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [← Finset.sum_add_distrib,← Finset.sum_filter]
    simp

/-- Pairwise square-root part of the exact calibrated-price
remainder. -/
noncomputable def observedShockSqrtRemainder (x y : ℝ) : ℝ :=
  x*y/2-(1+y)*x^2/(2*(1+Real.sqrt (1+x))^2)

/-- Split one exact row shock into its derivative and the two
quadratic kernel terms. -/
theorem observedShockRow_sub_eq {ι : Type*}
    (I : Finset ι) (a : ℝ) (B C t : ι → ℝ) (j : ι)
    (ht : ∀ i ∈ I, -1 ≤ t i) :
    observedShockRow I a B C t j-observedShockRow I a B C (fun _ => 0) j =
      observedShockLinearRow I a B C t j+
        ∑ i ∈ I, (B i*(t i*t j)+C i*observedShockSqrtRemainder (t i) (t j)) := by
  unfold observedShockRow observedShockLinearRow
  simp only [add_zero,Real.sqrt_one,mul_one,one_mul]
  rw [mul_add,Finset.mul_sum]
  have hEntry (i : ι) (hi : i ∈ I) :
      (1+t j)*(B i*(1+t i)+C i*Real.sqrt (1+t i)) =
        (B i+C i)+(B i+C i)*t j+((B i+C i/2)*t i+
          (B i*(t i*t j)+C i*observedShockSqrtRemainder (t i) (t j))) := by
    unfold observedShockSqrtRemainder
    have hEq := smile_sqrt_one_add_exact (ht i hi)
    calc
      _ = (1+t j)*(B i*(1+t i)+C i*(1+t i/2-t i^2/(2*(1+Real.sqrt (1+t i))^2))) :=
        congrArg (fun v => (1+t j)*(B i*(1+t i)+C i*v)) hEq
      _ = _ := by ring
  rw [Finset.sum_congr (rfl : I = I) hEntry]
  simp only [add_mul,Finset.sum_mul,Finset.sum_add_distrib,one_mul]
  ring

/-- The adjoint cancels the linear price variation exactly. The
remaining two coefficients are price-kernel weights minus the
adjoint-weighted market kernels. -/
theorem observedShock_exact_price_defect {ι : Type*} [Fintype ι]
    (I : ι → Finset ι) (A a adj t s : ι → ℝ) (pB pC B C : ι → ι → ℝ)
    (ht : ∀ j i, i ∈ I j → -1 ≤ t i)
    (hShock : ∀ j,
      observedShockRow (I j) (a j) (B j) (C j) t j-
        observedShockRow (I j) (a j) (B j) (C j) (fun _ => 0) j = s j)
    (hAdj : (∑ j, observedShockLinearRow (I j) (A j) (pB j) (pC j) t j) =
      ∑ j, adj j*observedShockLinearRow (I j) (a j) (B j) (C j) t j) :
    ((∑ j, observedShockRow (I j) (A j) (pB j) (pC j) t j)-
      (∑ j, observedShockRow (I j) (A j) (pB j) (pC j) (fun _ => 0) j))-(∑ j, adj j*s j) =
      ∑ j, ∑ i ∈ I j,
        ((pB j i-adj j*B j i)*(t i*t j)+
          (pC j i-adj j*C j i)*observedShockSqrtRemainder (t i) (t j)) := by
  have hExpand (aa : ι → ℝ) (bb cc : ι → ι → ℝ) (j : ι) :=
    observedShockRow_sub_eq (I j) (aa j) (bb j) (cc j) t j (ht j)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← hShock,hExpand]
  simp only [mul_add,Finset.sum_add_distrib,hAdj]
  rw [add_sub_add_left_eq_sub]
  simp only [sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Each signed pairwise contribution is dominated by a nonnegative
quadratic form with the allocated row weights of Proposition 25.1. -/
theorem observedShock_pair_remainder_weight_bound {x y r dB dC : ℝ}
    (hr : r < 1) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    let a := |dB|/2+|dC|/4
    let b := (1+r)*|dC|/(2*(1+Real.sqrt (1-r))^2)
    |dB*(x*y)+dC*observedShockSqrtRemainder x y| ≤ a*x^2+a*y^2+b*x^2 := by
  dsimp only [observedShockSqrtRemainder]
  have hr₀ := (abs_nonneg x).trans hx
  have hLower : 1-r ≤ 1+x := by linarith only [(abs_le.mp hx).1]
  have hY : 0 ≤ 1+y := by linarith only [(abs_le.mp hy).1,hr]
  have hY' : 1+y ≤ 1+r := by linarith only [(abs_le.mp hy).2]
  have hDen₀ : 0 < 2*(1+Real.sqrt (1-r))^2 := by positivity
  have hDen : 2*(1+Real.sqrt (1-r))^2 ≤ 2*(1+Real.sqrt (1+x))^2 := by
    have h := Real.sqrt_le_sqrt hLower
    have h' := add_le_add_right h 1
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+Real.sqrt (1-r) by positivity) h' 2]
  have hMix : 2*|x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hR :
      |(1+y)*x^2/(2*(1+Real.sqrt (1+x))^2)| ≤
        ((1+r)/(2*(1+Real.sqrt (1-r))^2))*x^2 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((1+r)*x^2)/(2*(1+Real.sqrt (1-r))^2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hY' (sq_nonneg _)) hDen₀ hDen
      _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_left hMix (abs_nonneg dB)
  have h₂ := mul_le_mul_of_nonneg_left hMix (abs_nonneg dC)
  have h₃ := mul_le_mul_of_nonneg_left hR (abs_nonneg dC)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul dB,abs_mul dC]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg dC))).trans ?_
  rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  have hBinary : |dB| * |x*y| ≤ (|dB|/2)*(x^2+y^2) := by nlinarith only [h₁]
  have hCross : |dC| * (|x*y|/2) ≤ (|dC|/4)*(x^2+y^2) := by nlinarith only [h₂]
  calc
    _ = |dB| * |x*y|+|dC| * (|x*y|/2)+
        |dC| * |(1+y)*x^2/(2*(1+Real.sqrt (1+x))^2)| := by ring
    _ ≤ (|dB|/2)*(x^2+y^2)+(|dC|/4)*(x^2+y^2)+
        |dC| * ((1+r)/(2*(1+Real.sqrt (1-r))^2)*x^2) :=
      add_le_add (add_le_add hBinary hCross) h₃
    _ = _ := by ring

/-- Combining the two allocations for each kernel pair gives the
scalar certificate with the same radius for every leverage shock. -/
theorem abs_observedShock_remainder_le_uniform {ι : Type*} [Fintype ι]
    (I : ι → Finset ι) (dB dC : ι → ι → ℝ) (t : ι → ℝ) {r : ℝ}
    (hr : r < 1) (ht : ∀ i, |t i| ≤ r) :
    let K := 1/2+(1+r)/(2*(1+Real.sqrt (1-r))^2)
    |∑ j, ∑ i ∈ I j, (dB j i*(t i*t j)+dC j i*observedShockSqrtRemainder (t i) (t j))| ≤
      r^2*((∑ j, ∑ i ∈ I j, |dB j i|)+K*(∑ j, ∑ i ∈ I j, |dC j i|)) := by
  dsimp only
  let K := 1/2+(1+r)/(2*(1+Real.sqrt (1-r))^2)
  have hSq (i : ι) : (t i)^2 ≤ r^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
  have hPair (j i : ι) :
      |dB j i*(t i*t j)+dC j i*observedShockSqrtRemainder (t i) (t j)| ≤
        r^2*(|dB j i|+K*|dC j i|) := by
    let a := |dB j i|/2+|dC j i|/4
    let b := (1+r)*|dC j i|/(2*(1+Real.sqrt (1-r))^2)
    have hr₀ := (abs_nonneg _).trans (ht i)
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    calc
      _ ≤ a*(t i)^2+a*(t j)^2+b*(t i)^2 :=
        observedShock_pair_remainder_weight_bound hr (ht i) (ht j)
      _ ≤ a*r^2+a*r^2+b*r^2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hSq i) ha)
          (mul_le_mul_of_nonneg_left (hSq j) ha)) (mul_le_mul_of_nonneg_left (hSq i) hb)
      _ = _ := by dsimp only [a,b,K]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, ∑ i ∈ I j, r^2*(|dB j i|+K*|dC j i|) :=
      Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hPair j i)
    _ = _ := by simp only [← Finset.mul_sum,Finset.sum_add_distrib,K]

/-- The two positive substitutions for the directional certificate
are expressed by row domination and a weighted finite Cauchy
inequality. The output weights are the coordinates of
Uᵀ(e ⊙ U1). -/
theorem observedShock_directional_quadratic_bound {ι : Type*} [Fintype ι]
    (U : ι → ι → ℝ) (e t s : ι → ℝ)
    (hU : ∀ i j, 0 ≤ U i j) (he : ∀ i, 0 ≤ e i)
    (ht : ∀ i, |t i| ≤ ∑ j, U i j*|s j|) :
    (∑ i, e i*(t i)^2) ≤
      ∑ j, (∑ i, U i j*(e i*(∑ k, U i k)))*(s j)^2 := by
  have hRow (i : ι) : (t i)^2 ≤ (∑ j, U i j)*∑ j, U i j*(s j)^2 := by
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
    rw [sq_abs] at hSq
    refine hSq.trans ?_
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    · exact fun j _ => hU i j
    · exact fun j _ => mul_nonneg (hU i j) (sq_nonneg _)
    · intro j _
      rw [mul_pow,sq_abs]
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ i, e i*((∑ j, U i j)*∑ j, U i j*(s j)^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hRow i) (he i)
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun _ _ => by ring

end DufetelleMath.MathematicalFinance
