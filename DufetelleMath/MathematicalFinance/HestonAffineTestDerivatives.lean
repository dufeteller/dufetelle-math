import DufetelleMath.MathematicalFinance.HestonAffineGenerator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Spatial and backward time derivatives of the Heston affine test. -/

open Complex Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

/-- The backward affine test at a price and factor state. -/
noncomputable def hestonBackwardAffineTest (A B : ℝ → ℂ) (T u t x y : ℝ) : ℂ :=
  Complex.exp (I*(u : ℂ)*(x : ℂ)+A (T-t)+B (T-t)*(y : ℂ))

private theorem heston_hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 x := by
  exact (hasDerivAt_id (x : ℂ)).comp_ofReal

/-- Price differentiation multiplies the test by the Fourier frequency. -/
theorem hasDerivAt_hestonBackwardAffineTest_price (A B : ℝ → ℂ) (T u t x y : ℝ) :
    HasDerivAt (fun v => hestonBackwardAffineTest A B T u t v y)
      ((I*(u : ℂ))*hestonBackwardAffineTest A B T u t x y) x := by
  have h := ((((heston_hasDerivAt_ofReal x).const_mul (I*(u : ℂ))).add_const (A (T-t))).add_const
    (B (T-t)*(y : ℂ))).cexp
  convert h using 1
  · rfl
  · rw [mul_one,mul_comm]
    rfl

/-- Factor differentiation multiplies the test by the Riccati coefficient. -/
theorem hasDerivAt_hestonBackwardAffineTest_factor (A B : ℝ → ℂ) (T u t x y : ℝ) :
    HasDerivAt (fun v => hestonBackwardAffineTest A B T u t x v)
      (B (T-t)*hestonBackwardAffineTest A B T u t x y) y := by
  have h := (((heston_hasDerivAt_ofReal y).const_mul (B (T-t))).const_add
    (I*(u : ℂ)*(x : ℂ)+A (T-t))).cexp
  convert h using 1
  · rfl
  · rw [mul_one,mul_comm]
    rfl

/-- The price curvature, mixed derivative and factor curvature are the
products of the formal exponential multipliers. -/
theorem hestonBackwardAffineTest_spatial_second (A B : ℝ → ℂ) (T u t x y : ℝ) :
    let J := I*(u : ℂ)
    let Φ := hestonBackwardAffineTest A B T u
    deriv (fun v => deriv (fun w => Φ t w y) v) x = J^2*Φ t x y ∧
    deriv (fun v => deriv (fun w => Φ t w v) x) y = J*B (T-t)*Φ t x y ∧
    deriv (fun v => deriv (fun w => Φ t x w) v) y = (B (T-t))^2*Φ t x y := by
  intro J Φ
  have hX (v w : ℝ) : deriv (fun s => Φ t s w) v = J*Φ t v w :=
    (hasDerivAt_hestonBackwardAffineTest_price A B T u t v w).deriv
  have hY (v : ℝ) : deriv (fun s => Φ t x s) v = B (T-t)*Φ t x v :=
    (hasDerivAt_hestonBackwardAffineTest_factor A B T u t x v).deriv
  have hXX := ((hasDerivAt_hestonBackwardAffineTest_price A B T u t x y).const_mul J).deriv
  have hXY := ((hasDerivAt_hestonBackwardAffineTest_factor A B T u t x y).const_mul J).deriv
  have hYY := ((hasDerivAt_hestonBackwardAffineTest_factor A B T u t x y).const_mul (B (T-t))).deriv
  simp_rw [hX,hY]
  exact ⟨hXX.trans (by ring),hXY.trans (by ring),hYY.trans (by ring)⟩

/-- Time differentiation of a backward test supplies the negative of the
sum of the affine time derivatives. -/
theorem hasDerivAt_hestonBackwardAffineTest_time {A B : ℝ → ℂ} {T u t x y : ℝ}
    {dA dB : ℂ} (hA : HasDerivAt A dA (T-t)) (hB : HasDerivAt B dB (T-t)) :
    HasDerivAt (fun v => hestonBackwardAffineTest A B T u v x y)
      (-(dA+dB*(y : ℂ))*hestonBackwardAffineTest A B T u t x y) t := by
  have ht : HasDerivAt (fun v : ℝ => T-v) (-1) t := by
    exact (hasDerivAt_id t).const_sub T
  have hA' := hA.scomp t ht
  have hB' := (hB.scomp t ht).mul_const (y : ℂ)
  have h := ((hA'.const_add (I*(u : ℂ)*(x : ℂ))).add hB').cexp
  convert h using 1
  · rfl
  · simp only [hestonBackwardAffineTest,Function.comp_apply,Pi.add_apply,neg_smul,one_smul]
    ring

end DufetelleMath.MathematicalFinance
