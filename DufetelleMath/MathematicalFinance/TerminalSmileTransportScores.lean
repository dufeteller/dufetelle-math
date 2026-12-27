/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Lamperti drift and differentiated transport densities for a terminal fixing. -/

open Function MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

/-- The reciprocal Lamperti leverage and its first two spatial
derivatives have the constants used in the terminal-window bound. -/
theorem terminalSmile_reciprocal_leverage_derivatives
    (p q w : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1/2)
    (hp : ∀ x, |p x| ≤ r) (hq : ∀ x, |q x| ≤ r) (hw : ∀ x, |w x| ≤ r)
    (hp' : ∀ x, HasDerivAt p (q x) x) (hq' : ∀ x, HasDerivAt q (w x) x) :
    let L := fun x => (1+p x)⁻¹
    ∀ x, 0 < L x ∧ L x ≤ 2 ∧
      deriv L x = -q x*(L x)^2 ∧
      deriv (deriv L) x = 2*(q x)^2*(L x)^3-w x*(L x)^2 ∧
      |deriv L x| ≤ 4*r ∧ |deriv (deriv L) x| ≤ 12*r := by
  intro L x
  have hBase (y : ℝ) : (1:ℝ)/2 ≤ 1+p y := by
    linarith only [(abs_le.mp (hp y)).1,hr₁]
  have hPos (y : ℝ) : 0 < 1+p y := (by norm_num : (0:ℝ) < 1/2).trans_le (hBase y)
  have hL (y : ℝ) : 0 < L y := inv_pos.mpr (hPos y)
  have hUpper (y : ℝ) : L y ≤ 2 := by
    change (1+p y)⁻¹ ≤ 2
    rw [← one_div]
    exact (div_le_iff₀ (hPos y)).2 (by linarith [hBase y])
  have hDL (y : ℝ) : HasDerivAt L (-q y*(L y)^2) y := by
    have hB : HasDerivAt (fun t => 1+p t) (q y) y := (hp' y).const_add 1
    have hd := hB.inv (hPos y).ne'
    convert hd using 1
    dsimp only [L]
    rw [inv_pow,div_eq_mul_inv]
  have hD₁ : deriv L = fun x => -q x*(L x)^2 := funext fun y => (hDL y).deriv
  have hD₂ (y : ℝ) : HasDerivAt (deriv L)
      (2*(q y)^2*(L y)^3-w y*(L y)^2) y := by
    rw [hD₁]
    have hn : HasDerivAt (fun t => -q t) (-w y) y := HasDerivAt.neg (hq' y)
    have hd := hn.mul ((hDL y).fun_pow 2)
    convert hd using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  refine ⟨hL x,hUpper x,(hDL x).deriv,(hD₂ x).deriv,?_,?_⟩
  · rw [(hDL x).deriv,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (L x))]
    exact (mul_le_mul (hq x) (pow_le_pow_left₀ (hL x).le (hUpper x) 2)
      (sq_nonneg _) hr).trans_eq (by ring)
  · rw [(hD₂ x).deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (hL x).le _)),abs_mul,
      abs_of_nonneg (sq_nonneg (L x))]
    have hQ : (q x)^2 ≤ r^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq x) 2
    have hT₁ : 2*(q x)^2*(L x)^3 ≤ 16*r^2 := by
      calc
        _ ≤ 2*r^2*(2:ℝ)^3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num))
            (pow_le_pow_left₀ (hL x).le (hUpper x) 3) (pow_nonneg (hL x).le _) (by positivity)
        _ = _ := by ring
    have hT₂ : |w x| *(L x)^2 ≤ 4*r :=
      (mul_le_mul (hw x) (pow_le_pow_left₀ (hL x).le (hUpper x) 2)
        (sq_nonneg _) hr).trans_eq (by ring)
    have hr₂ : r^2 ≤ r/2 := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr₁)]
    nlinarith only [hT₁,hT₂,hr₂]

/-- The derivative of the additive-clock drift is at most \(16r\).
It vanishes wherever the second and third profile derivatives do. -/
theorem terminalSmile_reciprocal_lamperti_drift_deriv
    (p q w G : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1/2)
    (hp : ∀ x, |p x| ≤ r) (hq : ∀ x, |q x| ≤ r) (hw : ∀ x, |w x| ≤ r)
    (hp' : ∀ x, HasDerivAt p (q x) x) (hq' : ∀ x, HasDerivAt q (w x) x)
    (hG : ∀ z, HasDerivAt G ((1+p (G z))⁻¹) z) :
    let L := fun x => (1+p x)⁻¹
    let g := fun z => (1-L (G z)-deriv L (G z))/2
    ∀ z, |deriv g z| ≤ 16*r ∧ (q (G z) = 0 → w (G z) = 0 → deriv g z = 0) := by
  intro L g z
  have hBudget := terminalSmile_reciprocal_leverage_derivatives p q w hr hr₁ hp hq hw hp' hq'
  obtain ⟨hPos,hUp,h₁,h₂,h₁B,h₂B⟩ := hBudget (G z)
  have hL (x : ℝ) : DifferentiableAt ℝ L x := by
    have hB : HasDerivAt (fun t => 1+p t) (q x) x := (hp' x).const_add 1
    exact hB.differentiableAt.inv (by
      have h := (abs_le.mp (hp x)).1
      linarith)
  have hL' (x : ℝ) : DifferentiableAt ℝ (deriv L) x := by
    have hEq : deriv L = fun y => -q y*(L y)^2 :=
      funext fun y => (hBudget y).2.2.1
    rw [hEq]
    have hn : DifferentiableAt ℝ (fun t => -q t) x := (hq' x).differentiableAt.neg
    exact hn.mul ((hL x).pow _)
  have hAt : HasDerivAt g ((-(deriv L (G z))-deriv (deriv L) (G z))*L (G z)/2) z := by
    have hB : HasDerivAt (fun x => 1-L x-deriv L x)
        (-(deriv L (G z))-deriv (deriv L) (G z)) (G z) := by
      simpa only [Pi.sub_apply] using
        HasDerivAt.fun_sub (HasDerivAt.const_sub 1 (hL (G z)).hasDerivAt) (hL' (G z)).hasDerivAt
    exact (hB.comp z (hG z)).div_const 2
  rw [hAt.deriv]
  constructor
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_pos hPos]
    have hSum : |-(deriv L (G z))-deriv (deriv L) (G z)| ≤ 16*r := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul hSum hUp hPos.le (by positivity))
      (by norm_num)).trans_eq (by ring)
  · intro hqz hwz
    rw [h₁,h₂,hqz,hwz]
    ring

private theorem smooth_compact_test_integral_by_parts
    {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hvS : HasCompactSupport v) :
    (∫ x, u x * deriv v x) = -∫ x, deriv u x * v x := by
  have huv : Integrable (u*v) :=
    (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hvS.mul_left
  have hD : Continuous (deriv v) := (contDiff_infty_iff_deriv.mp hv).2.continuous
  have huD : Continuous (deriv u) := (contDiff_infty_iff_deriv.mp hu).2.continuous
  have huv' : Integrable (u*deriv v) :=
    (hu.continuous.mul hD).integrable_of_hasCompactSupport hvS.deriv.mul_left
  have hu'v : Integrable (deriv u*v) :=
    (huD.mul hv.continuous).integrable_of_hasCompactSupport hvS.mul_left
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hu.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hv.differentiable (by simp) x).hasDerivAt) huv' hu'v huv

private theorem transport_test_deriv_comp
    {Φ H D : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hH : ContDiff ℝ ∞ H)
    (hD : ∀ x, D x * deriv Φ x = 1) :
    deriv H ∘ Φ = D * deriv (H ∘ Φ) := by
  funext x
  change deriv H (Φ x) = D x * deriv (H ∘ Φ) x
  rw [deriv_comp x (hH.differentiable (by simp) _) (hΦ.differentiable (by simp) _)]
  rw [mul_left_comm,hD,mul_one]

/-- Transfer the derivative of the observation test to the density
times the first transport variation. Its pullback has compact support. -/
theorem terminalSmile_transport_first_score_test
    (Φ H D A : ℝ → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hH : ContDiff ℝ ∞ H)
    (hD : ContDiff ℝ ∞ D) (hA : ContDiff ℝ ∞ A)
    (hRecip : ∀ x, D x * deriv Φ x = 1) (hSupp : HasCompactSupport (H ∘ Φ)) :
    (∫ x, A x * deriv H (Φ x)) =
      -∫ x, deriv (D*A) x * H (Φ x) := by
  calc
    _ = ∫ x, (D*A) x * deriv (H ∘ Φ) x := integral_congr_ae <| ae_of_all _ fun x => by
      change A x * (deriv H ∘ Φ) x = _
      rw [transport_test_deriv_comp hΦ hH hRecip]
      simp only [Pi.mul_apply]
      ring
    _ = _ := smooth_compact_test_integral_by_parts (hD.mul hA) (hH.comp hΦ) hSupp

/-- Transfer two derivatives from the product of first variations
and one derivative from the mixed variation. Both coefficients include
the base density, at the input of the terminal transport. -/
theorem terminalSmile_transport_mixed_score_test
    (Φ H D B C : ℝ → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hH : ContDiff ℝ ∞ H) (hD : ContDiff ℝ ∞ D)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hRecip : ∀ x, D x * deriv Φ x = 1) (hSupp : HasCompactSupport (H ∘ Φ)) :
    (∫ x, B x * deriv (deriv H) (Φ x) + C x * deriv H (Φ x)) =
      ∫ x, (deriv (D * deriv (D*B)) x - deriv (D*C) x) * H (Φ x) := by
  have hHS : ContDiff ℝ ∞ (deriv H) := (contDiff_infty_iff_deriv.mp hH).2
  have hSupp' : HasCompactSupport (deriv H ∘ Φ) := by
    rw [transport_test_deriv_comp hΦ hH hRecip]
    exact hSupp.deriv.mul_left
  have hSupp'' : HasCompactSupport (deriv (deriv H) ∘ Φ) := by
    rw [transport_test_deriv_comp hΦ hHS hRecip]
    exact hSupp'.deriv.mul_left
  have hDB : ContDiff ℝ ∞ (deriv (D*B)) := (contDiff_infty_iff_deriv.mp (hD.mul hB)).2
  have hDC : ContDiff ℝ ∞ (deriv (D*C)) := (contDiff_infty_iff_deriv.mp (hD.mul hC)).2
  have hDDB : ContDiff ℝ ∞ (deriv (D * deriv (D*B))) :=
    (contDiff_infty_iff_deriv.mp (hD.mul hDB)).2
  have iB : Integrable (fun x => B x * deriv (deriv H) (Φ x)) :=
    (hB.continuous.mul (((contDiff_infty_iff_deriv.mp hHS).2.continuous).comp hΦ.continuous)).integrable_of_hasCompactSupport
      hSupp''.mul_left
  have iC : Integrable (fun x => C x * deriv H (Φ x)) :=
    (hC.continuous.mul (hHS.continuous.comp hΦ.continuous)).integrable_of_hasCompactSupport
      hSupp'.mul_left
  have i₁ : Integrable (fun x => deriv (D * deriv (D*B)) x * H (Φ x)) :=
    (hDDB.continuous.mul (hH.continuous.comp hΦ.continuous)).integrable_of_hasCompactSupport
      hSupp.mul_left
  have i₂ : Integrable (fun x => deriv (D*C) x * H (Φ x)) :=
    (hDC.continuous.mul (hH.continuous.comp hΦ.continuous)).integrable_of_hasCompactSupport
      hSupp.mul_left
  rw [integral_add iB iC, terminalSmile_transport_first_score_test Φ (deriv H) D B hΦ hHS hD hB
    hRecip hSupp', terminalSmile_transport_first_score_test Φ H D (deriv (D*B)) hΦ hH hD hDB hRecip
    hSupp, terminalSmile_transport_first_score_test Φ H D C hΦ hH hD hC hRecip hSupp, neg_neg]
  rw [← sub_eq_add_neg]
  simp_rw [sub_mul]
  exact (integral_sub i₁ i₂).symm

/-- The relative first score is affine in the logarithmic derivative
of the reserve density. -/
theorem terminalSmile_transport_first_score_coefficients
    (p A : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hA : ContDiff ℝ ∞ A)
    {x : ℝ} (hpx : p x ≠ 0) :
    -deriv (p*A) x / p x = -deriv A x - (deriv p x / p x)*A x := by
  rw [deriv_mul (hp.differentiable (by simp) x) (hA.differentiable (by simp) x)]
  field_simp
  ring

/-- Expanding the exact mixed score exposes the three coefficients of
one and the first two relative derivatives of the reserve density. -/
theorem terminalSmile_transport_mixed_score_coefficients
    (p D B C : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hD : ContDiff ℝ ∞ D)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) {x : ℝ} (hpx : p x ≠ 0) :
    (deriv (D * deriv (p*B)) x - deriv (p*C) x) / p x =
      (deriv D x * deriv B x + D x * deriv (deriv B) x - deriv C x) +
      (deriv p x / p x) * (deriv D x * B x + 2 * D x * deriv B x - C x) +
      (deriv (deriv p) x / p x) * (D x * B x) := by
  have hp' := hp.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hD' := hD.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hB' := hB.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hC' := hC.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hSecond : ContDiff ℝ ∞ (deriv (p*B)) := (contDiff_infty_iff_deriv.mp (hp.mul hB)).2
  have hExpand : deriv (p*B) = deriv p * B + p * deriv B :=
    funext fun z => deriv_mul (hp' z) (hB' z)
  rw [deriv_mul (hD' x) (hSecond.differentiable (by simp) x),
    deriv_mul (hp' x) (hC' x),hExpand]
  have hpd := ((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)) x
  have hBd := ((contDiff_infty_iff_deriv.mp hB).2.differentiable (by simp : (∞:ℕ∞ω) ≠ 0)) x
  rw [deriv_add (hpd.mul (hB' x)) ((hp' x).mul hBd),deriv_mul hpd (hB' x),deriv_mul (hp' x) hBd]
  simp only [Pi.add_apply,Pi.mul_apply]
  field_simp
  ring

private theorem hasDerivAt_terminalReserve_gaussianPDFReal (m x : ℝ) {v : ℝ≥0}
    (hv : 0 < v) :
    HasDerivAt (gaussianPDFReal m v) (gaussianPDFReal m v x * (-(x-m)/(v:ℝ))) x := by
  let r := (v:ℝ)
  let c := Real.sqrt (2*Real.pi*r)
  have hr : 0 < r := hv
  have hInner : HasDerivAt (fun z : ℝ => -((z-m)^2)/(2*r)) (-(x-m)/r) x := by
    have h := ((((hasDerivAt_id x).sub_const m).fun_pow 2).neg).div_const (2*r)
    convert h using 1
    norm_num
    field_simp
    simp [id_eq,mul_comm]
  have hD : HasDerivAt (gaussianPDFReal m v)
      (c⁻¹*(Real.exp (-((x-m)^2)/(2*r))*(-(x-m)/r))) x := hInner.exp.const_mul _
  simpa only [gaussianPDFReal,c,r,mul_assoc] using hD

/-- For a standardized Gaussian reserve the relative first and second
density derivatives are respectively the linear and centred quadratic
scores. -/
theorem terminalSmile_gaussianPDFReal_relative_derivatives
    (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    let p := gaussianPDFReal m v
    let G := (x-m)/Real.sqrt (v:ℝ)
    deriv p x / p x = -G / Real.sqrt (v:ℝ) ∧
      deriv (deriv p) x / p x = (G^2-1)/(v:ℝ) := by
  intro p G
  have hr : 0 < (v:ℝ) := hv
  have hs := Real.sqrt_pos.2 hr
  have hP : 0 < p x := gaussianPDFReal_pos m v x (ne_of_gt hv)
  have hDeriv (y : ℝ) := hasDerivAt_terminalReserve_gaussianPDFReal m y hv
  have hEq : deriv p = fun y => p y * (-(y-m)/(v:ℝ)) := funext fun y => (hDeriv y).deriv
  have hQ : HasDerivAt (fun y : ℝ => -(y-m)/(v:ℝ)) (-(1:ℝ)/(v:ℝ)) x :=
    (((hasDerivAt_id x).sub_const m).neg).div_const _
  have h₂ : deriv (deriv p) x = p x * ((-(x-m)/(v:ℝ))^2 - 1/(v:ℝ)) := by
    rw [hEq]
    change deriv (p * fun y => -(y-m)/(v:ℝ)) x = _
    rw [((hDeriv x).mul hQ).deriv]
    ring
  have hSq := Real.sq_sqrt hr.le
  constructor
  · rw [hEq,mul_div_cancel_left₀ _ hP.ne']
    dsimp only [G]
    simp only [← neg_div,div_div,← pow_two,hSq]
  · rw [h₂,mul_div_cancel_left₀ _ hP.ne']
    dsimp only [G]
    simp only [div_pow,hSq]
    field_simp

end DufetelleMath.MathematicalFinance
