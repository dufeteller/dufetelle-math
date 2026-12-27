/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveLogBounds

/-! Construction of the actual value porteur of G0. This does not yet
construct the directional weak derivative witnesses. -/
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

theorem positive_epsilon_le_one (n : ℕ) : epsilon n ≤ 1 := by
  unfold epsilon
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem positive_epsilon_tendsto_zero : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))

variable {a : LocalVariance} {P : PositiveParameters}

def PositiveInput.logEta (F : PositiveInput a P) (n : ℕ) (w : ℝ×ℝ) : ℝ :=
  positiveLogEta (F.s (w.1,Real.exp w.2)) (epsilon n) (Real.exp w.2)

def PositiveInput.logDrift (F : PositiveInput a P) (n : ℕ) (w : ℝ×ℝ) : ℝ :=
  positiveLogDrift (F.mu (w.1,Real.exp w.2)) (F.s (w.1,Real.exp w.2)) (epsilon n) (Real.exp w.2)

def PositiveInput.logRho (F : PositiveInput a P) (w : CoefficientSpace) : ℝ :=
  F.rho (w.1,(w.2.1,Real.exp w.2.2))

theorem PositiveInput.logEta_bounds (F : PositiveInput a P) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 a.T) (z : ℝ) :
    0 < F.logEta n (t,z) ∧ F.logEta n (t,z) ≤ P.sPlus/Real.sqrt (epsilon n) :=
  positiveLogEta_bounds _ _ _ _ (Real.exp_pos _) (epsilon_pos n)
    (F.s_pos t ht _ (Real.exp_pos z)) (F.P2_values t ht _ (Real.exp_pos z)).2

theorem PositiveInput.logDrift_growth (F : PositiveInput a P) (n : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 a.T, ∀ z, |F.logDrift n (t,z)| ≤ C*Real.exp (e*z^2) := by
  let K := P.Cmu+P.sPlus^2/2
  have hK : 0 ≤ K := add_nonneg P.Cmu_nonneg (by positivity)
  refine ⟨P.Cmu+K*Real.exp (1/(4*e)),add_nonneg P.Cmu_nonneg (mul_nonneg hK (Real.exp_pos _).le),?_⟩
  intro t ht z
  have hb := positiveLogDrift_abs (F.mu (t,Real.exp z)) (F.s (t,Real.exp z))
    P.sPlus P.Cmu (epsilon n) z (epsilon_pos n).le (F.s_pos t ht _ (Real.exp_pos z)).le
    (F.P2_values t ht _ (Real.exp_pos z)).2 P.Cmu_nonneg (F.P1 t ht _ (Real.exp_pos z)).2
  have h₁ : Real.exp (-z) ≤ Real.exp (1/(4*e))*Real.exp (e*z^2) :=
    (Real.exp_le_exp.mpr (neg_le_abs z)).trans
      (by simpa only [one_mul,one_pow] using positive_exp_linear_gaussian 1 z e he)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hK
  have h₃ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ e*z^2)) P.Cmu_nonneg
  change |F.logDrift n (t,z)| ≤ _
  change |F.logDrift n (t,z)| ≤ P.Cmu+K*Real.exp (-z) at hb
  calc
    _ ≤ P.Cmu+K*Real.exp (-z) := hb
    _ ≤ _ := by linarith only [h₂,h₃]

/-- Uniform in the outer index: no inverse power of epsilon in this envelope. -/
theorem PositiveInput.logEta_inverse_envelope (F : PositiveInput a P) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 a.T) (z : ℝ) :
    |(F.logEta n (t,z))⁻¹| ≤ (3*Real.exp (P.lambda*Real.log 2)/P.sMinus)*
      Real.exp ((1+P.lambda)*max z 0) := by
  let y := Real.exp z
  let E := Real.exp (max z 0)
  have hy : 0 < y := Real.exp_pos _
  have hE : 1 ≤ E := Real.one_le_exp (le_max_right _ _)
  have hyE : y ≤ E := Real.exp_le_exp.mpr (le_max_left _ _)
  have hs := F.s_pos t ht y hy
  have he := epsilon_pos n
  have hu : 0 < y+epsilon n := add_pos hy he
  have hroot : Real.sqrt (y+epsilon n) ≤ 3*E := by
    have hh := Real.sq_sqrt hu.le
    have hnon := Real.sqrt_nonneg (y+epsilon n)
    have hb : Real.sqrt (y+epsilon n) ≤ y+epsilon n+1 := by nlinarith only [hh,sq_nonneg (Real.sqrt (y+epsilon n)-1/2)]
    linarith [positive_epsilon_le_one n]
  have hpow : 0 < (1+y)^P.lambda := Real.rpow_pos_of_pos (by positivity) _
  have hlow := (F.P2_values t ht y hy).1
  have hinv : (F.s (t,y))⁻¹ ≤ (1+y)^P.lambda/P.sMinus := by
    have hm := (div_le_iff₀ hpow).mp hlow
    rw [← one_div]
    apply (div_le_iff₀ hs).mpr
    rw [show (1+y)^P.lambda/P.sMinus*F.s (t,y) = ((1+y)^P.lambda*F.s (t,y))/P.sMinus by ring]
    apply (le_div_iff₀ P.sMinus_pos).mpr
    simpa only [one_mul,mul_one,mul_comm] using hm
  have hpowb := positive_one_add_exp_rpow z P.lambda P.lambda_nonneg
  change |(positiveLogEta (F.s (t,y)) (epsilon n) y)⁻¹| ≤ _
  rw [positiveLogEta,inv_div,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.le)]
  rw [div_eq_mul_inv (Real.sqrt (y+epsilon n)) (F.s (t,y))]
  calc
    _ ≤ (3*E)*((1+y)^P.lambda/P.sMinus) :=
      mul_le_mul hroot hinv (inv_nonneg.mpr hs.le) (by positivity : 0 ≤ 3*E)
    _ ≤ (3*E)*(Real.exp (P.lambda*(Real.log 2+max z 0))/P.sMinus) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowb P.sMinus_pos.le) (by positivity)
    _ = _ := by
      dsimp [E]
      rw [show P.lambda*(Real.log 2+max z 0) = P.lambda*Real.log 2+P.lambda*max z 0 by ring,
        Real.exp_add,show (1+P.lambda)*max z 0 = max z 0+P.lambda*max z 0 by ring,Real.exp_add]
      ring

theorem PositiveInput.logEta_inverse_growth (F : PositiveInput a P) (n : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 a.T, ∀ z, |(F.logEta n (t,z))⁻¹| ≤ C*Real.exp (e*z^2) := by
  let K := 3*Real.exp (P.lambda*Real.log 2)/P.sMinus
  have hK : 0 ≤ K := div_nonneg (by positivity) P.sMinus_pos.le
  refine ⟨K*Real.exp ((1+P.lambda)^2/(4*e)),mul_nonneg hK (Real.exp_pos _).le,?_⟩
  intro t ht z
  have h := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (max_le (le_abs_self z) (abs_nonneg z)) (by linarith [P.lambda_nonneg] : 0 ≤ 1+P.lambda))).trans
    (positive_exp_linear_gaussian (1+P.lambda) z e he)
  exact (F.logEta_inverse_envelope n t ht z).trans (by
    calc
      K*Real.exp ((1+P.lambda)*max z 0) ≤ K*(Real.exp ((1+P.lambda)^2/(4*e))*Real.exp (e*z^2)) :=
        mul_le_mul_of_nonneg_left h hK
      _ = _ := by ring)

/-- No approximate density or moment hypothesis enters the value construction. -/
def PositiveInput.coefficients (F : PositiveInput a P) (n : ℕ) : OriginalLSVCoefficientValues where
  T := a.T
  a := a.a
  b := F.logDrift n
  eta := F.logEta n
  ell := F.logV
  rho := F.logRho
  amin := a.amin
  amax := a.amax
  etaMax := P.sPlus/Real.sqrt (epsilon n)
  rhoStar := P.rhoStar
  Cd := max P.B (2*P.Cmu)
  amin_pos := a.amin_pos
  amin_le_amax := a.amin_le_amax
  etaMax_pos := div_pos P.sPlus_pos (Real.sqrt_pos.mpr (epsilon_pos n))
  rhoStar_nonneg := P.rhoStar_nonneg
  rhoStar_lt_one := P.rhoStar_lt_one
  Cd_nonneg := P.B_nonneg.trans (le_max_left _ _)
  a_measurable := a.measurable_a
  b_measurable := by
    have hm := F.mu_measurable
    have hs := F.s_measurable
    unfold PositiveInput.logDrift positiveLogDrift positiveLogEta
    fun_prop
  eta_measurable := by
    have hs := F.s_measurable
    unfold PositiveInput.logEta positiveLogEta
    fun_prop
  ell_measurable := by
    have hv := F.v_measurable
    have hc := F.c0_measurable
    unfold PositiveInput.logV PositiveInput.normalizedV
    fun_prop
  rho_measurable := by
    have hr := F.rho_measurable
    unfold PositiveInput.logRho
    fun_prop
  a_bounds := a.bounds
  eta_bounds := F.logEta_bounds n
  rho_bound := fun t ht x z => F.P4_values t ht x _ (Real.exp_pos z)
  b_growth := F.logDrift_growth n
  b_one_sided := fun t ht z => positiveLogDrift_one_sided _ _ _ _ _ _ _ z
    (epsilon_pos n).le (F.s_pos t ht _ (Real.exp_pos z)).le
    (F.P2_values t ht _ (Real.exp_pos z)).2 P.B_nonneg P.Cmu_nonneg
    (by linarith [P.feller]) (F.P1 t ht _ (Real.exp_pos z)).1 (F.P1 t ht _ (Real.exp_pos z)).2
  eta_inverse_growth := F.logEta_inverse_growth n
  ell_subquadratic := F.logV_subquadratic

end
end LSV.PositiveFactor.Scaffold
