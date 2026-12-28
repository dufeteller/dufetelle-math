/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankProfile

/-! The inverse square-root lift for lower-order moment currents. The
increment is regular at zero even though the stationary section is
singular there. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

noncomputable def cirMovingInverseRankProfile (ν rate b y : ℝ) :=
  Real.exp (b*y/2) * (Real.sqrt (rate*y/ν))⁻¹

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate
local notation "τ[" heavy "]" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "F" => cirMovingRankProfile ν rate
local notation "I" => cirMovingInverseRankProfile ν rate

include hν hr in
/-- The factor from the mean value estimate cancels the inverse root,
leaving the regular endpoint profile. -/
theorem cirMovingInverseRankProfile_increment {b c a y : ℝ}
    (hb : b ≤ a) (hc : c ≤ a) (hy : 0 ≤ y) :
    |I b y - I c y| ≤ (|b-c|/2)*(ν/rate) * F a y := by
  have shift (d : ℝ) : I d y = Real.exp (-(a-d)*y/2) * I a y := by
    unfold cirMovingInverseRankProfile
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  have h := cirInverseTilt_increment_le_factor (sub_nonneg.mpr hb) (sub_nonneg.mpr hc) hy
  rw [show (a-b)-(a-c) = -(b-c) by ring,abs_neg] at h
  have hp := zero_lt_one.trans hν
  have he : y * (Real.sqrt (rate*y/ν))⁻¹ = (ν/rate)*Real.sqrt (rate*y/ν) := by
    rcases hy.eq_or_lt with rfl|hy'
    · simp
    have hm : 0 < rate*y/ν := by positivity
    apply mul_right_cancel₀ (Real.sqrt_pos.mpr hm).ne'
    rw [mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hm).ne',mul_one,mul_assoc,←sq,Real.sq_sqrt hm.le]
    field_simp
  have hi : 0 ≤ I a y := by unfold cirMovingInverseRankProfile; positivity
  rw [shift b,shift c,←sub_mul,abs_mul,abs_of_nonneg hi]
  apply (mul_le_mul_of_nonneg_right h hi).trans_eq
  unfold cirMovingInverseRankProfile cirMovingRankProfile
  linear_combination (|b-c|/2 * Real.exp (a*y/2))*he

include hν hr in
theorem memLp_cirMovingInverseRankProfile (heavy : Bool) (b : ℝ) (hb : b ≤ rate/4) :
    MemLp (I b) 2 τ[heavy] := by
  have hp := zero_lt_one.trans hν
  let c := (|b-0|/2)*(ν/rate)
  have hc : 0 ≤ c := by unfold c; positivity
  have h₀ : MemLp (I 0) 2 τ[heavy] := by
    unfold cirMovingInverseRankProfile
    simpa only [zero_mul,zero_div,Real.exp_zero,one_mul] using
      (cirRankOneFactorProfiles_memLp hν hr heavy).2
  have hd : MemLp (I b - I 0) 2 τ[heavy] := by
    have hf := (memLp_cirMovingRankProfile hp hr heavy (rate/4) (by linarith)).const_mul c
    refine hf.mono (by unfold cirMovingInverseRankProfile; fun_prop) ?_
    have hn : ∀ᵐ y ∂τ[heavy], 0 ≤ y :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_nonneg_gammaMeasure ν rate)
    filter_upwards [hn] with y hy
    rw [Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (cirMovingInverseRankProfile_increment hν hr hb (show 0 ≤ rate/4 by positivity) hy).trans
      (le_abs_self _)
  simpa only [sub_add_cancel] using hd.add h₀

noncomputable def cirInverseRankProfileCost (heavy : Bool) :=
  (ν/rate/2) * ‖(memLp_cirMovingRankProfile (zero_lt_one.trans hν) hr heavy
    (rate/4) (by linarith)).toLp _‖

theorem norm_cirMovingInverseRankProfile_sub_le (heavy : Bool) {b c : ℝ}
    (hb : b ≤ rate/4) (hc : c ≤ rate/4) :
    let h₁ := memLp_cirMovingInverseRankProfile hν hr heavy b hb
    let h₂ := memLp_cirMovingInverseRankProfile hν hr heavy c hc
    ‖(h₁.sub h₂).toLp (I b-I c)‖ ≤ |b-c| * cirInverseRankProfileCost hν hr heavy := by
  intro h₁ h₂
  let h := memLp_cirMovingRankProfile (zero_lt_one.trans hν) hr heavy (rate/4) (by linarith)
  have hn : ∀ᵐ y ∂τ[heavy], 0 ≤ y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_nonneg_gammaMeasure ν rate)
  change _ ≤ |b-c| * (ν/rate/2 * ‖h.toLp _‖)
  rw [←mul_assoc,show |b-c| * (ν/rate/2) = |b-c|/2 * (ν/rate) by ring]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hn,(h₁.sub h₂).coeFn_toLp,h.coeFn_toLp] with y hy hs he
  have hp : 0 ≤ F (rate/4) y := by unfold cirMovingRankProfile; positivity
  rw [hs,he,Pi.sub_apply,Real.norm_eq_abs,Real.norm_of_nonneg hp]
  exact cirMovingInverseRankProfile_increment hν hr hb hc hy

end DufetelleMath.MathematicalFinance
