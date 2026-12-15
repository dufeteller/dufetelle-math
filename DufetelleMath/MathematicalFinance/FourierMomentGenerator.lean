import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The finite Fourier and CIR moment generator used in §52.1. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A Fourier monomial in log price and an ordinary monomial in variance. -/
noncomputable def fourierVarianceTest (k : ℝ) (m : ℤ) (j : ℕ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I*m*k*x)*(y:ℂ)^j

/-- The differential generator at fixed time, acting on complex-valued
tests of log price and variance. The physical coefficients are real. -/
noncomputable def hestonLogDifferentialGenerator
    (κ θ ξ ρ : ℝ) (leverage : ℝ → ℂ) (test : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (y:ℂ)*(leverage x)^2/2*
    (deriv (fun u => deriv (fun v => test v y) u) x-deriv (fun v => test v y) x) +
  (ρ:ℂ)*ξ*y*leverage x*deriv (fun u => deriv (test u) y) x +
  (κ:ℂ)*(θ-y)*deriv (test x) y + (ξ:ℂ)^2*y/2*deriv (deriv (test x)) y

private theorem hasDerivAt_fourierVarianceTest_x (k : ℝ) (m : ℤ) (j : ℕ) (x y : ℝ) :
    HasDerivAt (fun z => fourierVarianceTest k m j z y)
      ((Complex.I*m*k)*fourierVarianceTest k m j x y) x := by
  have hCast : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 x := by
    have h := Complex.ofRealCLM.hasDerivAt (x := x)
    change HasDerivAt (fun z : ℝ => (z:ℂ)) ((1:ℝ):ℂ) x at h
    simpa only [Complex.ofReal_one] using h
  have hd := ((hCast.const_mul (Complex.I*m*k)).cexp.mul_const ((y:ℂ)^j))
  convert hd using 1
  · rfl
  · unfold fourierVarianceTest
    ring

private theorem hasDerivAt_fourierVarianceTest_y (k : ℝ) (m : ℤ) (j : ℕ) (x y : ℝ) :
    HasDerivAt (fourierVarianceTest k m j x) ((j:ℂ)*fourierVarianceTest k m (j-1) x y) y := by
  have hCast : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 y := by
    have h := Complex.ofRealCLM.hasDerivAt (x := y)
    change HasDerivAt (fun z : ℝ => (z:ℂ)) ((1:ℝ):ℂ) y at h
    simpa only [Complex.ofReal_one] using h
  have hd := (hCast.pow j).const_mul (Complex.exp (Complex.I*m*k*x))
  convert hd using 1
  · rfl
  · unfold fourierVarianceTest
    ring

private theorem fourierVarianceTest_weighted_lower
    (k : ℝ) (m : ℤ) (j : ℕ) (x y : ℝ) :
    (y:ℂ)*((j:ℂ)*fourierVarianceTest k m (j-1) x y) =
      (j:ℂ)*fourierVarianceTest k m j x y := by
  cases j with
  | zero => simp
  | succ j => simp only [Nat.add_sub_cancel, fourierVarianceTest,pow_succ]; ring

private theorem fourierVarianceTest_weighted_second
    (k : ℝ) (m : ℤ) (j : ℕ) (x y : ℝ) :
    (y:ℂ)*((j:ℂ)*((j-1:ℕ):ℂ)*fourierVarianceTest k m (j-1-1) x y) =
      (j:ℂ)*((j:ℂ)-1)*fourierVarianceTest k m (j-1) x y := by
  cases j with
  | zero => simp
  | succ j =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel, add_sub_cancel_right]
      rw [show (y:ℂ)*(((j:ℂ)+1)*(j:ℂ)*fourierVarianceTest k m (j-1) x y) =
        ((j:ℂ)+1)*((y:ℂ)*((j:ℂ)*fourierVarianceTest k m (j-1) x y)) by ring,
        fourierVarianceTest_weighted_lower,mul_assoc]

private theorem fourierVarianceTest_weighted_raise (k : ℝ) (m : ℤ) (j : ℕ) (x y : ℝ) :
    (y:ℂ)*fourierVarianceTest k m j x y = fourierVarianceTest k m (j+1) x y := by
  simp only [fourierVarianceTest,pow_succ]
  ring

/-- Exact generator on a Fourier moment before substituting the finite
Fourier series for the leverage and its square. -/
theorem hestonLogDifferentialGenerator_fourierVarianceTest
    (κ θ ξ ρ k : ℝ) (leverage : ℝ → ℂ) (m : ℤ) (j : ℕ) (x y : ℝ) :
    let f := Complex.I*(m:ℂ)*k
    hestonLogDifferentialGenerator κ θ ξ ρ leverage (fourierVarianceTest k m j) x y =
      (f^2-f)/2*(leverage x)^2*fourierVarianceTest k m (j+1) x y +
      (j:ℂ)*ρ*ξ*f*leverage x*fourierVarianceTest k m j x y -
      (j:ℂ)*κ*fourierVarianceTest k m j x y +
      (j:ℂ)*((κ:ℂ)*θ+((j:ℂ)-1)*(ξ:ℂ)^2/2)*fourierVarianceTest k m (j-1) x y := by
  let f := Complex.I*(m:ℂ)*k
  have dx (i : ℕ) (u v : ℝ) : deriv (fun s => fourierVarianceTest k m i s v) u =
      f*fourierVarianceTest k m i u v := (hasDerivAt_fourierVarianceTest_x k m i u v).deriv
  have dy (i : ℕ) (u v : ℝ) : deriv (fourierVarianceTest k m i u) v =
      (i:ℂ)*fourierVarianceTest k m (i-1) u v := (hasDerivAt_fourierVarianceTest_y k m i u v).deriv
  have dxx : deriv (fun u => f*fourierVarianceTest k m j u y) x =
      f*(f*fourierVarianceTest k m j x y) :=
    ((hasDerivAt_fourierVarianceTest_x k m j x y).const_mul f).deriv
  have dyy : deriv (fun v => (j:ℂ)*fourierVarianceTest k m (j-1) x v) y =
      (j:ℂ)*(((j-1:ℕ):ℂ)*fourierVarianceTest k m (j-1-1) x y) :=
    ((hasDerivAt_fourierVarianceTest_y k m (j-1) x y).const_mul (j:ℂ)).deriv
  have dxy : deriv (fun u => (j:ℂ)*fourierVarianceTest k m (j-1) u y) x =
      (j:ℂ)*(f*fourierVarianceTest k m (j-1) x y) :=
    ((hasDerivAt_fourierVarianceTest_x k m (j-1) x y).const_mul (j:ℂ)).deriv
  dsimp only [hestonLogDifferentialGenerator]
  change (y:ℂ)*(leverage x)^2/2*
    (deriv (fun u => deriv (fun v => fourierVarianceTest k m j v y) u) x-
      deriv (fun v => fourierVarianceTest k m j v y) x) +
    _ + _ + _ = _
  simp_rw [dx,dy]
  have dyFun := funext (dy j x)
  rw [dxx,dxy,dyFun,dyy]
  have h : (y:ℂ)*(leverage x)^2/2*
      (f*(f*fourierVarianceTest k m j x y)-f*fourierVarianceTest k m j x y) +
      (ρ:ℂ)*ξ*y*leverage x*((j:ℂ)*(f*fourierVarianceTest k m (j-1) x y)) +
      (κ:ℂ)*((θ:ℂ)-y)*((j:ℂ)*fourierVarianceTest k m (j-1) x y) +
      (ξ:ℂ)^2*y/2*((j:ℂ)*(((j-1:ℕ):ℂ)*fourierVarianceTest k m (j-1-1) x y)) =
    (f^2-f)/2*(leverage x)^2*((y:ℂ)*fourierVarianceTest k m j x y) +
      (ρ:ℂ)*ξ*f*leverage x*((y:ℂ)*((j:ℂ)*fourierVarianceTest k m (j-1) x y)) +
      (κ:ℂ)*θ*((j:ℂ)*fourierVarianceTest k m (j-1) x y) -
      (κ:ℂ)*((y:ℂ)*((j:ℂ)*fourierVarianceTest k m (j-1) x y)) +
      (ξ:ℂ)^2/2*((y:ℂ)*((j:ℂ)*((j-1:ℕ):ℂ)*fourierVarianceTest k m (j-1-1) x y)) := by ring
  rw [h,fourierVarianceTest_weighted_raise,fourierVarianceTest_weighted_lower,
    fourierVarianceTest_weighted_second]
  ring

private theorem fourierVarianceTest_add_frequency (k : ℝ) (m d : ℤ) (j : ℕ) (x y : ℝ) :
    Complex.exp (Complex.I*(d:ℂ)*k*x)*fourierVarianceTest k m j x y =
      fourierVarianceTest k (m+d) j x y := by
  simp only [fourierVarianceTest,Int.cast_add]
  rw [← mul_assoc,← Complex.exp_add]
  ring_nf

/-- The finite Fourier generator table of §52.1, including the lower
CIR moment at zero order where its coefficient vanishes. -/
theorem hestonLogDifferentialGenerator_fourierMomentTable
    (κ θ ξ ρ k : ℝ) (leverage : ℝ → ℂ) (frequencies : Finset ℤ) (L V : ℤ → ℂ)
    (m : ℤ) (j : ℕ) (x y : ℝ)
    (hL : leverage x = ∑ d ∈ frequencies, L d*Complex.exp (Complex.I*(d:ℂ)*k*x))
    (hV : (leverage x)^2 = ∑ d ∈ frequencies, V d*Complex.exp (Complex.I*(d:ℂ)*k*x)) :
    let f := Complex.I*(m:ℂ)*k
    hestonLogDifferentialGenerator κ θ ξ ρ leverage (fourierVarianceTest k m j) x y =
      (∑ d ∈ frequencies, (f^2-f)/2*V d*fourierVarianceTest k (m+d) (j+1) x y) +
      (∑ d ∈ frequencies, (j:ℂ)*ρ*ξ*f*L d*fourierVarianceTest k (m+d) j x y) -
      (j:ℂ)*κ*fourierVarianceTest k m j x y +
      (j:ℂ)*((κ:ℂ)*θ+((j:ℂ)-1)*(ξ:ℂ)^2/2)*fourierVarianceTest k m (j-1) x y := by
  rw [hestonLogDifferentialGenerator_fourierVarianceTest,hV,hL]
  simp only [Finset.mul_sum,Finset.sum_mul]
  congr 1
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    conv_rhs => rw [← fourierVarianceTest_add_frequency]
    ring
  · apply Finset.sum_congr rfl
    intro d _
    conv_rhs => rw [← fourierVarianceTest_add_frequency]
    ring

end DufetelleMath.MathematicalFinance
