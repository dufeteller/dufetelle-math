/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveM1
import LSV.Heston.CIR.MomentEvolution
import Mathlib.Analysis.Calculus.MeanValue

/-! The CIR coefficients instantiate the positive-factor assumptions. -/

open MeasureTheory Set Filter
open scoped NNReal
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open PositiveFactor.Scaffold

private theorem constant_positiveLocalLipschitz (c : ℝ) :
    PositiveLocalLipschitz (fun _ => c) := by
  intro l u _ _
  refine ⟨0, ?_⟩
  intro x hx y hy
  simp

private theorem log_positiveLocalLipschitz : PositiveLocalLipschitz Real.log := by
  intro l u hl _
  let K : ℝ≥0 := ⟨l⁻¹, inv_nonneg.mpr hl.le⟩
  refine ⟨K, (convex_Icc l u).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun y => y⁻¹) ?_ ?_⟩
  · intro y hy
    exact (Real.hasDerivAt_log (hl.trans_le hy.1).ne').hasDerivWithinAt
  · intro y hy
    have hy₀ : 0 < y := hl.trans_le hy.1
    change ‖y⁻¹‖ ≤ l⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hy₀.le)]
    exact (inv_le_inv₀ hy₀ hl).mpr hy.1

def CIRParameters.positiveParameters (P : CIRParameters) : PositiveParameters where
  A := P.kappa * P.theta
  B := P.kappa
  Cmu := P.kappa * (P.theta + 1)
  sMinus := P.xi
  sPlus := P.xi
  cv := 1
  Cv := 1
  gamma := 1
  omega := 0
  mv := 1
  mMinus := 0
  lambda := 0
  d := 0
  L := 1
  rhoStar := |P.rho|
  A_pos := mul_pos P.kappa_pos P.theta_pos
  B_nonneg := P.kappa_pos.le
  Cmu_nonneg := mul_nonneg P.kappa_pos.le (by linarith [P.theta_pos])
  sMinus_pos := P.xi_pos
  sMinus_le_sPlus := le_rfl
  cv_pos := zero_lt_one
  Cv_pos := zero_lt_one
  gamma_nonneg := zero_le_one
  omega_nonneg := le_rfl
  mv_nonneg := zero_le_one
  mMinus_nonneg := le_rfl
  lambda_nonneg := le_rfl
  d_nonneg := le_rfl
  L_nonneg := zero_le_one
  rhoStar_nonneg := abs_nonneg _
  rhoStar_lt_one := P.rho_bound
  threshold := by
    simp only [add_zero, max_self]
    apply (lt_div_iff₀ (sq_pos_of_pos P.xi_pos)).2
    rw [one_mul]
    nlinarith only [P.feller]

theorem CIRParameters.positiveParameters_nu (P : CIRParameters) :
    P.positiveParameters.nu = P.nu := by
  unfold CIRParameters.positiveParameters PositiveParameters.nu CIRParameters.nu
  congr 1
  ring

theorem CIRParameters.positiveParameters_gstar (P : CIRParameters) :
    P.positiveParameters.gstar = 1 := by
  simp [CIRParameters.positiveParameters, PositiveParameters.gstar]

def CIRParameters.positiveInput (P : CIRParameters) (A : LocalVariance) :
    PositiveInput A P.positiveParameters where
  mu := fun w => P.kappa * (P.theta - w.2)
  s := fun _ => P.xi
  v := Prod.snd
  rho := fun _ => P.rho
  c0 := fun _ => 0
  mu_measurable := measurable_const.mul (measurable_const.sub measurable_snd)
  s_measurable := measurable_const
  v_measurable := measurable_snd
  rho_measurable := measurable_const
  c0_measurable := measurable_const
  P1 := by
    intro t ht y hy
    change P.kappa*P.theta-P.kappa*y ≤ P.kappa*(P.theta-y) ∧
      |P.kappa*(P.theta-y)| ≤ P.kappa*(P.theta+1)*(1+y)
    constructor
    · rw [mul_sub]
    · rw [abs_mul, abs_of_pos P.kappa_pos, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ P.kappa_pos.le
      calc
        |P.theta-y| ≤ P.theta+y := by
          simpa only [abs_of_pos P.theta_pos, abs_of_pos hy] using abs_sub P.theta y
        _ ≤ (P.theta+1)*(1+y) := by
          nlinarith only [P.theta_pos, hy, mul_nonneg P.theta_pos.le hy.le]
  P2_values := by
    intro t ht y hy
    change P.xi / (1+y) ^ (0 : ℝ) ≤ P.xi ∧ P.xi ≤ P.xi
    rw [Real.rpow_zero, div_one]
    exact ⟨le_rfl, le_rfl⟩
  P2_lipschitz := ae_of_all _ (fun _ => constant_positiveLocalLipschitz P.xi)
  P2_derivative := ae_of_all _ (fun w => by
    change |w.2 * deriv (fun _ : ℝ => P.xi) w.2| ≤ 1 * (1 + w.2 ^ (0 : ℝ))
    simp [Real.rpow_zero])
  v_pos := fun _ _ _ hy => hy
  P3_values := by
    intro t ht y hy
    change 1 * min 1 (y ^ (1 : ℝ)) / (1+y) ^ (0 : ℝ) ≤ Real.exp (-0)*y ∧
      Real.exp (-0)*y ≤ 1*(1+y ^ (1 : ℝ)+y ^ (-(0 : ℝ)))
    simp only [Real.rpow_one, Real.rpow_zero, neg_zero, Real.exp_zero, one_mul, div_one]
    exact ⟨min_le_right _ _, by linarith⟩
  P3_lipschitz := ae_of_all _ (fun _ => log_positiveLocalLipschitz)
  P3_derivative := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc.preimage measurable_fst |>.inter
        (measurableSet_Ioi.preimage measurable_snd))] with w hw
    change |w.2 * deriv Real.log w.2| ≤ 1 * (1 + w.2 ^ (0 : ℝ))
    rw [(Real.hasDerivAt_log hw.2.ne').deriv, mul_inv_cancel₀ hw.2.ne']
    norm_num [Real.rpow_zero]
  P4_values := fun _ _ _ _ _ => le_rfl
  P4_lipschitz := ae_of_all _ (fun _ => constant_positiveLocalLipschitz P.rho)
  P4_derivative := ae_of_all _ (fun w => by
    change |w.2.2 * deriv (fun _ : ℝ => P.rho) w.2.2| ≤ 1 * (1 + w.2.2 ^ (0 : ℝ))
    simp [Real.rpow_zero])

theorem CIRParameters.positiveInitialData (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 < w.2)
    (hprice : Integrable (fun w : ℝ × ℝ => Real.exp w.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun w : ℝ × ℝ => w.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun w : ℝ × ℝ => w.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    PositiveInitialData P.positiveParameters μ := by
  refine ⟨hpos, ?_, ?_, hprice⟩
  · intro m hm
    let n := ⌈m⌉₊
    have hn : 0 < n := Nat.ceil_pos.mpr hm
    have hdom := (integrable_const (1 : ℝ)).add (hpositive n hn)
    refine hdom.mono' (measurable_snd.pow_const m).aestronglyMeasurable ?_
    filter_upwards [hpos] with w hw
    change ‖w.2 ^ m‖ ≤ 1 + w.2 ^ n
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hw.le m)]
    by_cases h : w.2 ≤ 1
    · exact (Real.rpow_le_one hw.le h hm.le).trans (le_add_of_nonneg_right (pow_nonneg hw.le n))
    · have hle := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (Nat.le_ceil m)
      rw [Real.rpow_natCast] at hle
      exact hle.trans (le_add_of_nonneg_left zero_le_one)
  · intro p hp hpν
    exact hinverse p hp (P.positiveParameters_nu ▸ hpν)

end
end LSV.Heston
