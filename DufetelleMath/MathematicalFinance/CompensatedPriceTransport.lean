/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! Conservation of the price marginal in the compensated tangent coordinates. -/

open MeasureTheory Set
open scoped Topology

namespace DufetelleMath.MathematicalFinance

/-- Along a characteristic of `−D`, the product of the scalar price
density and the flow Jacobian has zero time derivative. -/
theorem hasDerivAt_compensatedPriceTransport_mass {q : ℝ × ℝ → ℝ} {X J : ℝ → ℝ}
    {t D Dx qx : ℝ} {q' : (ℝ × ℝ) →L[ℝ] ℝ}
    (hq : HasFDerivAt q q' (t,X t))
    (hqX : q' (0,1) = qx) (hqT : q' (1,0) = D*qx+Dx*q (t,X t))
    (hX : HasDerivAt X (-D) t) (hJ : HasDerivAt J (-Dx*J t) t) :
    HasDerivAt (fun s => q (s,X s)*J s) 0 t := by
  have hPath : HasDerivAt (fun s : ℝ => (s,X s)) (1,-D) t := (hasDerivAt_id t).prodMk hX
  have hVelocity : q' (1,-D) = Dx*q (t,X t) := by
    rw [show ((1,-D) : ℝ × ℝ) = (1,0)+(-D) • (0,1) by ext <;> simp [smul_eq_mul],
      map_add,map_smul,hqX,hqT,smul_eq_mul]
    ring
  have hAlong : HasDerivAt (fun s => q (s,X s)) (Dx*q (t,X t)) t := by
    rw [← hVelocity]
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hq hPath rfl
  have h := hAlong.mul hJ
  convert h using 1
  ring

/-- On a closed time interval a characteristic preserves the physical
price mass. This identity expresses the fixed pivot of the transported
problem once the characteristic and its Jacobian have been constructed. -/
theorem compensatedPriceTransport_mass_eq {q : ℝ × ℝ → ℝ} {X J D Dx Qx : ℝ → ℝ}
    {q' : ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hC : ContinuousOn (fun s => q (s,X s)*J s) (Icc a b))
    (hq : ∀ t ∈ Ioo a b, HasFDerivAt q (q' t) (t,X t))
    (hqX : ∀ t ∈ Ioo a b, q' t (0,1) = Qx t)
    (hqT : ∀ t ∈ Ioo a b, q' t (1,0) = D t*Qx t+Dx t*q (t,X t))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (-D t) t)
    (hJ : ∀ t ∈ Ioo a b, HasDerivAt J (-Dx t*J t) t) : q (b,X b)*J b = q (a,X a)*J a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hC
    (fun t ht => hasDerivAt_compensatedPriceTransport_mass (hq t ht) (hqX t ht) (hqT t ht) (hX t ht) (hJ t ht))
    (intervalIntegrable_const (c := (0:ℝ)))
  simp only [intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h.symm

/-- The characteristic Jacobian starting at one equals the exponential
of the integral of the negative price drift derivative. -/
theorem compensatedPriceTransport_jacobian_eq {a b : ℝ} (hab : a ≤ b) {J Dx : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc a b)) (hDx : Continuous Dx) (hInitial : J a = 1)
    (hRate : ∀ t ∈ Ioo a b, HasDerivAt J (-(Dx t)*J t) t) :
    J b = Real.exp (-(∫ x in a..b, Dx x)) := by
  let I := fun t => ∫ x in a..t, Dx x
  let F := fun t => Real.exp (I t)*J t
  have hI' (t : ℝ) : HasDerivAt I (Dx t) t :=
    intervalIntegral.integral_hasDerivAt_right (hDx.intervalIntegrable a t)
      (hDx.stronglyMeasurableAtFilter volume (𝓝 t)) hDx.continuousAt
  have hI : Continuous I := continuous_iff_continuousAt.mpr fun t => (hI' t).continuousAt
  have hF : ContinuousOn F (Icc a b) := (Real.continuous_exp.comp hI).continuousOn.mul hJ
  have hDeriv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F 0 t := by
    have h := (hI' t).exp.mul (hRate t ht)
    convert h using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hDeriv
    (intervalIntegrable_const (c := (0:ℝ)))
  have he : Real.exp (I b)*J b = 1 := by
    simp only [intervalIntegral.integral_zero, F, I, intervalIntegral.integral_same,
      Real.exp_zero,hInitial,mul_one] at h
    linarith only [h]
  rw [Real.exp_neg,← one_div]
  apply (eq_div_iff (Real.exp_pos (I b)).ne').mpr
  rw [mul_comm]
  exact he

/-- Uniform two-sided Jacobian bounds for the compensated price transport. -/
theorem compensatedPriceTransport_jacobian_bounds {a b L : ℝ} (hab : a ≤ b) {J Dx : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc a b)) (hDx : Continuous Dx) (hInitial : J a = 1)
    (hRate : ∀ t ∈ Ioo a b, HasDerivAt J (-(Dx t)*J t) t)
    (hBound : ∀ t ∈ Icc a b, |Dx t| ≤ L) :
    Real.exp (-(L*(b-a))) ≤ J b ∧ J b ≤ Real.exp (L*(b-a)) := by
  have hI := intervalIntegral.abs_integral_le_integral_abs (f := Dx) (μ := volume) hab
  have hAbs : IntervalIntegrable (fun t => |Dx t|) volume a b := hDx.abs.intervalIntegrable a b
  have hM := intervalIntegral.integral_mono_on hab hAbs (intervalIntegrable_const (c := L)) hBound
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) L] at hM
  obtain ⟨hl,hu⟩ := abs_le.mp (hI.trans hM)
  rw [compensatedPriceTransport_jacobian_eq hab hJ hDx hInitial hRate]
  exact ⟨Real.exp_le_exp.mpr (by linarith only [hu]),Real.exp_le_exp.mpr (by linarith only [hl])⟩

/-- Bounds on the Jacobian give the two price-increment bounds, so a
strictly positive lower bound yields a Lipschitz inverse on the range. -/
theorem compensatedPriceTransport_increment_bounds {a b m M : ℝ} (hab : a ≤ b) {X J : ℝ → ℝ}
    (hX : ContinuousOn X (Icc a b)) (hJ : ∀ x ∈ Ioo a b, HasDerivAt X (J x) x)
    (hBound : ∀ x ∈ Ioo a b, m ≤ J x ∧ J x ≤ M) :
    m*(b-a) ≤ X b-X a ∧ X b-X a ≤ M*(b-a) := by
  rcases hab.eq_or_lt with he | hlt
  · simp [he]
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope X hlt hX
    (fun x hx => (hJ x hx).differentiableAt.differentiableWithinAt)
  rw [(hJ c hc).deriv] at he
  obtain ⟨hl,hu⟩ := hBound c hc
  rw [he] at hl hu
  exact ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp hl,(div_le_iff₀ (sub_pos.mpr hlt)).mp hu⟩

/-- A monotone onto price characteristic preserving density times Jacobian
transports the whole weighted pivot integral. Integrability is equivalent
in physical and transported coordinates. -/
theorem compensatedPriceTransport_integral_eq {X J q₀ q : ℝ → ℝ} (f : ℝ → ℝ)
    (hX : ∀ x, HasDerivAt X (J x) x) (hMono : Monotone X) (hSurj : Function.Surjective X)
    (hMass : ∀ x, q (X x)*J x = q₀ x) :
    (∫ x, q x*f x) = (∫ x, q₀ x*f (X x)) ∧
      (Integrable (fun x => q x*f x) ↔ Integrable (fun x => q₀ x*f (X x))) := by
  have hd : ∀ x ∈ univ, HasDerivWithinAt X (J x) univ x := fun x _ => (hX x).hasDerivWithinAt
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ hd (hMono.monotoneOn univ)
    (fun x => q x*f x)
  have he := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ hd (hMono.monotoneOn univ)
    (fun x => q x*f x)
  have hEq (x : ℝ) : J x*(q (X x)*f (X x)) = q₀ x*f (X x) := by
    rw [← hMass x]
    ring
  simp only [Set.image_univ_of_surjective hSurj, setIntegral_univ,integrableOn_univ,smul_eq_mul,hEq] at hi he
  exact ⟨hi,he⟩

/-- A characteristic of a bounded price drift stays within drift bound
times elapsed time of its initial price. -/
theorem compensatedPriceTransport_offset_le {a b L : ℝ} (hab : a ≤ b) {X D : ℝ → ℝ}
    (hX : ContinuousOn X (Icc a b)) (hD : IntervalIntegrable D volume a b)
    (hDerivative : ∀ t ∈ Ioo a b, HasDerivAt X (-D t) t)
    (hBound : ∀ t ∈ Icc a b, |D t| ≤ L) : |X b-X a| ≤ L*(b-a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hX hDerivative hD.neg
  rw [intervalIntegral.integral_neg] at h
  rw [← h,abs_neg]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have he := intervalIntegral.integral_mono_on hab hD.abs (intervalIntegrable_const (c := L)) hBound
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) L] using he

/-- A differentiable characteristic with positive Jacobian and bounded
price displacement covers the whole real price line. -/
theorem compensatedPriceTransport_monotone_surjective {X J : ℝ → ℝ} {M : ℝ}
    (hX : ∀ x, HasDerivAt X (J x) x) (hJ : ∀ x, 0 < J x) (hOffset : ∀ x, |X x-x| ≤ M) :
    StrictMono X ∧ Function.Surjective X := by
  refine ⟨strictMono_of_deriv_pos fun x => (hX x).deriv.symm ▸ hJ x,?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hOffset 0)
  have hContinuous : Continuous X := continuous_iff_continuousAt.mpr fun x => (hX x).continuousAt
  intro y
  have hLow : X (y-M) ≤ y := by linarith only [(abs_le.mp (hOffset (y-M))).2]
  have hHigh : y ≤ X (y+M) := by linarith only [(abs_le.mp (hOffset (y+M))).1]
  have hMem := intermediate_value_Icc (show y-M ≤ y+M by linarith) hContinuous.continuousOn ⟨hLow,hHigh⟩
  obtain ⟨x,_,hx⟩ := hMem
  exact ⟨x,hx⟩

end DufetelleMath.MathematicalFinance
