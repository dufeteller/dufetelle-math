/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedProfileDerivatives
import Foundations.Analysis.TimeEnergyOperator

/-! The coefficient profile P1 through P4 for price-independent marked
variance. Its vertical derivative hypotheses are separate from the norm
of the analytic directions, which only controls their horizontal jets. -/

open MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open LSV.PositiveFactor.Scaffold LSV.Heston DufetelleMath.Analysis
attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T κ θ ξ r δ M : ℝ} {n : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T n : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "V" => cirJointVarianceValue
local notation "eb[" e "]" => cirFactorDirectionB e.1
local notation "es[" e "]" => cirFactorDirectionE e.1
local notation "ev[" e "," t "," y "]" => V e.2.1 t (0,y)
local notation "er[" e "," t "," x "," y "]" => V e.2.2 t (x,y)

/-- Extra vertical regularity used only for the positive-factor profile.
All derivatives and identities are on the physical open half-line. -/
structure IsCIRPositiveDirection (M : ℝ) (e : Param) : Prop where
  independent : ∀ t x y, 0 < y → V e.2.1 t (x,y) = ev[e,t,y]
  variance : ∀ t y, 0 < y → |deriv (fun z => ev[e,t,z]) y| ≤ M
  correlation : ∀ t x y, 0 < y → |deriv (fun z => er[e,t,x,z]) y| ≤ M

variable (hT : 0 ≤ T)
local notation "cl" => clampTimeInterval hT

private theorem log_slice {e : Param} {t : Θ}
    (h : ∀ y : ℝ, 0 < y → 0 < y*(1+ev[e,t,y])) :
    PositiveLocalLipschitz (fun y => Real.log (y*(1+ev[e,t,y]))) := by
  apply cirPositiveLocalLipschitz
  have hd := cirPerturbedVerticalSmooth e.2.1 t 0
  exact (contDiffOn_id.mul (contDiffOn_const.add hd)).log (fun y hy => (h y hy).ne')

/-- The clamped representatives are defined at all real times. On the given
horizon their values agree with the original directions. The local variance
object only supplies the horizon of the positive-factor contract. -/
noncomputable def IsCIRPerturbedCoefficientBall.positiveInput
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (ρ : Θ → ℝ → ℝ) (hρ : Measurable (fun z : Θ × ℝ => ρ z.1 z.2))
    (hρb : ∀ t x, |ρ t x| ≤ r) (e : Param) (he : ‖e‖ ≤ δ)
    (hv : IsCIRPositiveDirection M e) (A : LocalVariance) :
    PositiveInput A (h.positiveParameters hr hM) where
  mu := fun z => κ*(θ-z.2)+(1+z.2)*eb[e] (cl z.1) z.2
  s := fun z => ξ*(1+es[e] (cl z.1) z.2)
  v := fun z => z.2*(1+ev[e,(cl z.1),z.2])
  rho := fun z => ρ (cl z.1) z.2.1 + er[e,(cl z.1),z.2.1,z.2.2]
  c0 := fun _ => 0
  mu_measurable := (measurable_const.mul (measurable_const.sub measurable_snd)).add
    ((measurable_const.add measurable_snd).mul ((cirFactorDirectionB_jointlyMeasurable e.1).comp
      (((cl).measurable.comp measurable_fst).prodMk measurable_snd)))
  s_measurable := measurable_const.mul (measurable_const.add
    ((cirFactorDirectionE_jointlyMeasurable e.1).comp
      (((cl).measurable.comp measurable_fst).prodMk measurable_snd)))
  v_measurable := measurable_snd.mul (measurable_const.add
    ((cirJointVarianceValue_jointlyMeasurable e.2.1).comp
      (((cl).measurable.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))))
  rho_measurable := (hρ.comp (((cl).measurable.comp measurable_fst).prodMk measurable_snd.fst)).add
    ((cirJointVarianceValue_jointlyMeasurable e.2.2).comp
      (((cl).measurable.comp measurable_fst).prodMk measurable_snd))
  c0_measurable := measurable_const
  P1 := fun t _ y hy => h.drift_bounds hy.le ((cirPerturbedDirection_bounds e (cl t) 0 y).1.trans he)
  P2_values := by
    intro t _ y hy
    have hh := (h.coefficients e he (cl t) 0 y hy.le (hρb (cl t) 0)).volatility_multiplier
    change ξ*(1-δ)/(1+y)^(0:ℝ) ≤ ξ*(1+es[e] (cl t) y) ∧ ξ*(1+es[e] (cl t) y) ≤ ξ*(1+δ)
    rw [Real.rpow_zero,div_one]
    exact ⟨mul_le_mul_of_nonneg_left hh.1 h.xi_pos.le,mul_le_mul_of_nonneg_left hh.2 h.xi_pos.le⟩
  P2_lipschitz := ae_of_all _ fun t => cirPositiveLocalLipschitz
    (contDiffOn_const.mul (contDiffOn_const.add (e.1.property.1 (cl t))))
  P2_derivative := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc.preimage measurable_fst |>.inter
        (measurableSet_Ioi.preimage measurable_snd))] with z hz
    change |z.2 * deriv (fun y => ξ*(1+es[e] (cl z.1) y)) z.2| ≤
      (1+ξ*δ+2*M)*(1+z.2^(1:ℝ))
    rw [Real.rpow_one]
    exact h.volatilityDerivative hM (f := es[e] (cl z.1)) (e.1.property.1 _) hz.2
      ((cirPerturbedDirection_bounds e (cl z.1) 0 z.2).2.2.2.2.trans he)
  v_pos := fun t _ y hy => lt_of_lt_of_le (mul_pos h.multiplier_pos hy)
    (h.coefficients e he (cl t) 0 y hy.le (hρb (cl t) 0)).variance_lower
  P3_values := by
    intro t _ y hy
    have hh := h.coefficients e he (cl t) 0 y hy.le (hρb (cl t) 0)
    change (1-δ)*min 1 (y^(1:ℝ))/(1+y)^(0:ℝ) ≤ Real.exp (-0)*(y*(1+ev[e,(cl t),y])) ∧
      Real.exp (-0)*(y*(1+ev[e,(cl t),y])) ≤ (1+δ)*(1+y^(1:ℝ)+y^(-(0:ℝ)))
    simp only [Real.rpow_one,Real.rpow_zero,neg_zero,Real.exp_zero,one_mul,div_one]
    exact ⟨hh.variance_min,hh.variance_growth.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (add_nonneg zero_le_one h.radius_pos.le))⟩
  P3_lipschitz := ae_of_all _ fun t => log_slice (e := e) (t := cl t) fun y hy =>
    lt_of_lt_of_le (mul_pos h.multiplier_pos hy)
      (h.coefficients e he (cl t) 0 y hy.le (hρb (cl t) 0)).variance_lower
  P3_derivative := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc.preimage measurable_fst |>.inter
        (measurableSet_Ioi.preimage measurable_snd))] with z hz
    change |z.2 * deriv (fun y => Real.log (y*(1+ev[e,(cl z.1),y]))) z.2| ≤
      (1+ξ*δ+2*M)*(1+z.2^(1:ℝ))
    rw [Real.rpow_one]
    exact h.logVarianceDerivative hM (cirPerturbedVerticalSmooth e.2.1 (cl z.1) 0) hz.2
      ((cirPerturbedDirection_bounds e (cl z.1) 0 z.2).2.2.1.trans he) (hv.variance _ _ hz.2)
  P4_values := fun t _ x y hy => (h.coefficients e he (cl t) x y hy.le (hρb (cl t) x)).correlation
  P4_lipschitz := ae_of_all _ fun z => cirPositiveLocalLipschitz
    (f := fun y => ρ (cl z.1) z.2 + er[e,(cl z.1),z.2,y])
    ((contDiffOn_const (c := ρ (cl z.1) z.2)).add (cirPerturbedVerticalSmooth e.2.2 (cl z.1) z.2))
  P4_derivative := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc.preimage measurable_fst |>.inter
        (measurableSet_Ioi.preimage measurable_snd.snd))] with z hz
    change |z.2.2 * deriv (fun y => ρ (cl z.1) z.2.1 + er[e,(cl z.1),z.2.1,y]) z.2.2| ≤
      (1+ξ*δ+2*M)*(1+z.2.2^(1:ℝ))
    rw [Real.rpow_one]
    exact h.correlationDerivative hM _ (cirPerturbedVerticalSmooth e.2.2 (cl z.1) z.2.1)
      hz.2 (hv.correlation _ _ _ hz.2)

end DufetelleMath.MathematicalFinance
