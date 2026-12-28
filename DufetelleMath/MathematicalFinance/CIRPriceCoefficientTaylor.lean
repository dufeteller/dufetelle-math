/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients

/-! Uniform first-order expansion of a translated physical coefficient. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

/-- A Lipschitz price derivative gives a quadratic scalar Taylor error. -/
theorem norm_priceTaylorRemainder_le (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖deriv f x-deriv f y‖ ≤ K * |x-y|) (x h : ℝ) :
    ‖f (x+h)-f x-h*deriv f x‖ ≤ K * |h|^2 := by
  let F (t : ℝ) := f (x+t)-t*deriv f x
  have hF (t : ℝ) : HasDerivAt F (deriv f (x+t)-deriv f x) t := by
    have h₀ := (hf (x+t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
    have h₁ := (hasDerivAt_id t).mul_const (deriv f x)
    simpa only [F,Function.comp_def,id_eq,mul_one,one_mul] using h₀.fun_sub h₁
  have hAbs (t : ℝ) (ht : t ∈ uIcc 0 h) : |t| ≤ |h| := by
    rcases le_total 0 h with hh | hh
    · rw [uIcc_of_le hh] at ht
      rw [abs_of_nonneg ht.1,abs_of_nonneg hh]
      exact ht.2
    · rw [uIcc_of_ge hh] at ht
      rw [abs_of_nonpos ht.2,abs_of_nonpos hh,neg_le_neg_iff]
      exact ht.1
  have hB (t : ℝ) (ht : t ∈ uIcc 0 h) : ‖deriv F t‖ ≤ K * |h| := by
    rw [(hF t).deriv]
    have he := hLip (x+t) x
    rw [add_sub_cancel_left] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hAbs t ht) hK)
  have hE := (convex_Icc (min 0 h) (max 0 h)).norm_image_sub_le_of_norm_deriv_le
    (f := F) (fun t _ => (hF t).differentiableAt) hB left_mem_uIcc right_mem_uIcc
  have hE' : ‖f (x+h)-h*deriv f x-f x‖ ≤ K * |h| * |h| := by
    simpa only [F,add_zero,zero_mul,sub_zero,Real.norm_eq_abs] using hE
  rw [show f (x+h)-f x-h*deriv f x = f (x+h)-h*deriv f x-f x by ring,pow_two,← mul_assoc]
  exact hE'

/-- The quadratic Taylor bound passes to the genuine bounded CIR
coefficient classes on either physical weight. -/
theorem norm_cirPriceShiftCoefficient_taylorRemainder_le {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
    (b bₓ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) (f : ℝ × ℝ → ℝ)
    (hb : b =ᵐ[cirEnergyMeasure ν rate j heavy] f)
    (hbₓ : bₓ =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => deriv (fun x => f (x,z.2)) z.1)
    (hf : ∀ y, Differentiable ℝ (fun x => f (x,y))) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x t y, ‖deriv (fun s => f (s,y)) x-deriv (fun s => f (s,y)) t‖ ≤ K * |x-t|) :
    ‖cirPriceShiftCoefficient hν hr j h heavy b-b-h • bₓ‖ ≤ K * |h|^2 := by
  let μ := cirEnergyMeasure ν rate j heavy
  let a := cirPriceShiftCoefficient hν hr j h heavy b
  have h₀ : 0 ≤ K * |h|^2 := by positivity
  apply cirCoefficient_norm_le_of_ae j heavy h₀
  filter_upwards [cirPriceShiftCoefficient_ae hν hr j h heavy b,
    (quasiMeasurePreserving_cirPriceShift hν hr j h heavy).ae_eq_comp hb,hb,hbₓ,
    Lp.coeFn_sub (a-b) (h • bₓ),Lp.coeFn_sub a b,Lp.coeFn_smul h bₓ] with z ha hf' h₁ h₂ hd hs hm
  change a z = b (z.1+h,z.2) at ha
  change b (z.1+h,z.2) = f (z.1+h,z.2) at hf'
  change ‖(a-b-h • bₓ) z‖ ≤ _
  rw [hd,Pi.sub_apply,hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,ha,hf',h₁,h₂]
  exact norm_priceTaylorRemainder_le (fun x => f (x,z.2)) (hf z.2) hK
    (fun x t => hLip x t z.2) z.1 h

end DufetelleMath.MathematicalFinance
