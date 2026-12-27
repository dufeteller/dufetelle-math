/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Differentiated currents at a compensated product reference. -/

open MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

/-- The diagonal density variation and compensating crossed variation give
the centered tangent current in the price coordinate. The entire crossed
variation is in the price current, leaving the vertical current in the
stationary factor form. The values `q`, `π`, `a`, `m`, `D` and `C` refer to
one point of the reference. -/
theorem compensatedProduct_centeredTangentCurrents
    {x y a q π m D C b η2 ux uy kx : ℝ}
    {aq uPrice kPrice uFactor Cπ η2π : ℝ → ℝ}
    (hPrice : HasDerivAt aq (2*q*D-a*q) x) (hPriceValue : aq x = a*q)
    (hUPrice : HasDerivAt uPrice ux x) (hK : HasDerivAt kPrice kx x)
    (hUFactor : HasDerivAt uFactor uy y) (hUValue : uFactor y = uPrice x)
    (hComp : HasDerivAt Cπ (D*(1-m)*π) y) (hCompValue : Cπ y = C*π)
    (hStationary : HasDerivAt η2π (2*b*π) y) (hFactorValue : η2π y = η2*π) :
    let jx := deriv (fun z => aq z*(m*π)*(uPrice z-kPrice z)) x/2 +
      (a*q)*(m*π)*(uPrice x-kPrice x)/2 +
      deriv (fun z => q*Cπ z*(uFactor z-kPrice x/2)) y
    let jy := deriv (fun z => q*η2π z*uFactor z) y/2 - b*q*π*uFactor y
    jx = q*π*(a*m*(ux-kx)/2 + C*uy + D*(uPrice x-(1+m)*kPrice x/2)) ∧
      jy = q*π*η2*uy/2 := by
  intro jx jy
  have hUx : HasDerivAt (fun z => uPrice z-kPrice z) (ux-kx) x := hUPrice.sub hK
  have hUy : HasDerivAt (fun z => uFactor z-kPrice x/2) uy y := hUFactor.sub_const (kPrice x/2)
  have hd : deriv (fun z => aq z*(m*π)*(uPrice z-kPrice z)) x =
      (2*q*D-a*q)*(m*π)*(uPrice x-kPrice x)+aq x*(m*π)*(ux-kx) :=
    ((hPrice.mul_const (m*π)).mul hUx).deriv
  have hc : deriv (fun z => q*Cπ z*(uFactor z-kPrice x/2)) y =
      q*(D*(1-m)*π)*(uFactor y-kPrice x/2)+q*Cπ y*uy := ((hComp.const_mul q).mul hUy).deriv
  have hf : deriv (fun z => q*η2π z*uFactor z) y =
      q*(2*b*π)*uFactor y+q*η2π y*uy := ((hStationary.const_mul q).mul hUFactor).deriv
  refine ⟨?_,?_⟩
  · dsimp only [jx]
    rw [hd,hc,hPriceValue,hCompValue,hUValue]
    ring
  · dsimp only [jy]
    rw [hf,hFactorValue]
    ring

/-- The purely scalar marginal lift carries no vertical current. Its price
current accounts for the usual scalar diffusion and the transport by `D`. -/
theorem compensatedProduct_scalarTangentCurrent
    {x y a q π m D b lx : ℝ} {aq l Cπ η2π : ℝ → ℝ}
    (hPrice : HasDerivAt aq (2*q*D-a*q) x) (hPriceValue : aq x = a*q)
    (hL : HasDerivAt l lx x) (hComp : HasDerivAt Cπ (D*(1-m)*π) y)
    (hStationary : HasDerivAt η2π (2*b*π) y) :
    let jx := deriv (fun z => aq z*(m*π)*l z) x/2 + (a*q)*(m*π)*l x/2 +
      deriv (fun z => q*Cπ z*l x) y
    let jy := deriv (fun z => q*η2π z*l x) y/2 - b*q*π*l x
    jx = q*π*(a*m*lx/2+D*l x) ∧ jy = 0 := by
  intro jx jy
  have hd : deriv (fun z => aq z*(m*π)*l z) x =
      (2*q*D-a*q)*(m*π)*l x+aq x*(m*π)*lx := ((hPrice.mul_const (m*π)).mul hL).deriv
  have hc := ((hComp.const_mul q).mul_const (l x)).deriv
  have hf := ((hStationary.const_mul q).mul_const (l x)).deriv
  refine ⟨?_,?_⟩
  · dsimp only [jx]
    rw [hd,hc,hPriceValue]
    ring
  · dsimp only [jy]
    rw [hf]
    ring

/-- Splitting off the scalar lifted current leaves the weighted centred
source `(m−1) Bₕ` after a market-only perturbation. This is the current form
before the last horizontal derivative, so the weak source needs only one
price derivative of the test. -/
theorem compensatedProduct_centeredSource_eq (a m lₓ H D h : ℝ) :
    m*H + D*(1-m)*h/(2*a) + (m-1)*a*lₓ/2 - H =
      (m-1)*(a*lₓ/2+H-D*h/(2*a)) := by ring

/-- The diagonal energy inequality at a compensated product reference.
The tested balance, principal coercivity, lower-order current estimate
and dual source bound give the exact constants of equation (9). -/
theorem compensatedProduct_tangentEnergy_le {ρ a J K Q B E E' diss principal lower source : ℝ}
    (hρ : ρ < 1) (ha : 0 < a) (hJ : 1 ≤ J) (hDiss : 0 ≤ diss)
    (hprincipal : (1-ρ)/2*diss ≤ principal) (hlower : -(K*Q*E/2) ≤ lower)
    (hsource : source ≤ Real.sqrt ((J-1)/a)*B*Real.sqrt diss)
    (hbalance : E'+principal+lower = source) :
    E'+(1-ρ)/4*diss ≤ K*Q*E/2 + (J-1)/((1-ρ)*a)*B^2 := by
  have hκ : 0 < 1-ρ := sub_pos.mpr hρ
  let d := Real.sqrt diss
  let b := Real.sqrt ((J-1)/a)*B
  have hd : d^2 = diss := Real.sq_sqrt hDiss
  have hb : b^2 = ((J-1)/a)*B^2 := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hJ) ha.le)]
  have hYoung := two_mul_le_add_mul_sq (a := d) (b := b) (show 0 < (1-ρ)/2 from by positivity)
  have hinv : ((1-ρ)/2)⁻¹ = 2/(1-ρ) := by rw [← one_div,one_div_div]
  rw [hd,hb,hinv] at hYoung
  have hCoefficient : 2/(1-ρ)*(((J-1)/a)*B^2) = 2*((J-1)/((1-ρ)*a)*B^2) := by
    field_simp
  rw [hCoefficient] at hYoung
  have hS : source ≤ b*d := hsource
  rw [show 2*d*b = 2*(b*d) by ring] at hYoung
  linarith only [hbalance,hprincipal,hlower,hS,hYoung]

/-- Integration of the diagonal lower-order mean term on a smooth price
interval gives the derivative of the scalar price current. The endpoint
condition holds for tests with price support strictly inside the interval. -/
theorem integral_compensatedProduct_meanCorrection_eq {a b : ℝ} (hab : a ≤ b)
    {J k : ℝ → ℝ} (hJ : ContDiff ℝ 1 J) (hk : ContDiff ℝ 1 k)
    (ha : J a*(k a)^2 = 0) (hb : J b*(k b)^2 = 0) :
    (∫ x in a..b, J x*k x*deriv k x/2) = -(∫ x in a..b, deriv J x*(k x)^2/4) := by
  let E := fun x => J x*k x*deriv k x/2
  let F := fun x => deriv J x*(k x)^2/4
  let H := fun x => J x*(k x)^2/4
  have hC : Continuous H := (hJ.continuous.mul (hk.continuous.pow 2)).div_const _
  have he : Continuous E := ((hJ.continuous.mul hk.continuous).mul hk.continuous_deriv_one).div_const _
  have hf : Continuous F := (hJ.continuous_deriv_one.mul (hk.continuous.pow 2)).div_const _
  have hD (x : ℝ) (_ : x ∈ Ioo a b) : HasDerivAt H (F x+E x) x := by
    have h := (((hJ.differentiable (by norm_num) x).hasDerivAt).mul
      ((hk.differentiable (by norm_num) x).hasDerivAt.pow 2)).div_const 4
    convert h using 1
    simp only [F,E,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hC.continuousOn hD
    ((hf.add he).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (f := F) (g := E) (hf.intervalIntegrable a b)
    (he.intervalIntegrable a b)] at h
  simp only [H,ha,hb,zero_div,sub_zero] at h
  change (∫ x in a..b, E x) = -(∫ x in a..b, F x)
  linarith only [h]

/-- The factor derivative of the compensating flux against a test is the
centred factor moment. The endpoint condition encodes the natural boundary
term before passing to the whole factor domain. -/
theorem integral_compensatedProduct_crossedCurrent_eq {a b D : ℝ}
    {Cπ π m u : ℝ → ℝ} (hab : a ≤ b) (hC : ContDiff ℝ 1 Cπ) (hu : ContDiff ℝ 1 u)
    (hπ : ContinuousOn π (Icc a b)) (hm : ContinuousOn m (Icc a b))
    (hD : ∀ x ∈ Ioo a b, HasDerivAt Cπ (D*(1-m x)*π x) x)
    (hEnd : Cπ b*u b = Cπ a*u a) :
    (∫ x in a..b, Cπ x*deriv u x) =
      D*((∫ x in a..b, m x*π x*u x)-(∫ x in a..b, π x*u x)) := by
  let A := fun x => m x*π x*u x
  let B := fun x => π x*u x
  let F := fun x => Cπ x*deriv u x
  let H := fun x => Cπ x*u x
  have hH : Continuous H := hC.continuous.mul hu.continuous
  have hF : Continuous F := hC.continuous.mul hu.continuous_deriv_one
  have hA : IntervalIntegrable A volume a b :=
    ((hm.mul hπ).mul hu.continuous.continuousOn).intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable B volume a b :=
    (hπ.mul hu.continuous.continuousOn).intervalIntegrable_of_Icc hab
  have hDiff (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt H (D*B x-D*A x+F x) x := by
    have h := (hD x hx).mul (hu.differentiable (by norm_num) x).hasDerivAt
    convert h using 1
    dsimp only [A,B,F]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hH.continuousOn hDiff
    (((hB.const_mul D).sub (hA.const_mul D)).add (hF.intervalIntegrable a b))
  rw [intervalIntegral.integral_add ((hB.const_mul D).sub (hA.const_mul D)) (hF.intervalIntegrable a b),
    intervalIntegral.integral_sub (hB.const_mul D) (hA.const_mul D),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  change _ = Cπ b*u b-Cπ a*u a at h
  rw [hEnd,sub_self] at h
  change (∫ x in a..b, F x) = _
  rw [mul_sub]
  exact eq_sub_of_add_eq' (by linarith only [h])

end DufetelleMath.MathematicalFinance
