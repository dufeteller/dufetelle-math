/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaNorm
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Half-exponential sections of the normalized square root for a moving
CIR pivot. Positive and negative exponents have a common envelope. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

/-- The factor in the conjugated lift at parameter b. The observation
uses the opposite parameter. -/
noncomputable def cirMovingRankProfile (ν rate b y : ℝ) : ℝ :=
  Real.exp (b*y/2) * Real.sqrt (rate*y/ν)

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate
local notation "τ[" heavy "]" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "F" => cirMovingRankProfile ν rate

include hν hr in
private theorem integrable_rank_sq (b : ℝ) (hb : b < rate) (n : ℕ) :
    Integrable (fun y => y^n * (F b y)^2) γ := by
  refine ((integrable_gammaMeasure_expTilt_pow hν hr hb (n+1)).const_mul (rate/ν)).congr ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  unfold cirMovingRankProfile
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(b*y/2) = b*y by push_cast; ring, pow_succ]
  ring

include hν hr in
theorem memLp_cirMovingRankProfile_pow (heavy : Bool) (b : ℝ) (hb : b < rate) (n : ℕ) :
    MemLp (fun y => y^n * F b y) 2 τ[heavy] := by
  let σ (y : ℝ) := if heavy then 1+y else 1
  have hc : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  apply (memLp_two_iff_integrable_sq (by unfold cirMovingRankProfile; fun_prop)).mpr
  rw [integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi := integrable_rank_sq hν hr b hb (n*2)
  have he : Integrable (fun y => σ y*(y^(n*2)*(F b y)^2)) γ := by
    cases heavy
    · simpa only [σ,Bool.false_eq_true,↓reduceIte,one_mul] using hi
    · refine (hi.add (integrable_rank_sq hν hr b hb (n*2+1))).congr ?_
      exact ae_of_all _ fun y => by simp only [σ,↓reduceIte,Pi.add_apply,pow_succ]; ring
  refine he.congr ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  have hs : 0 ≤ σ y := by cases heavy <;> simp [σ]; positivity
  rw [ENNReal.toReal_ofReal hs,smul_eq_mul,mul_pow,←pow_mul]

include hν hr in
theorem memLp_cirMovingRankProfile (heavy : Bool) (b : ℝ) (hb : b < rate) :
    MemLp (F b) 2 τ[heavy] := by
  simpa only [pow_zero,one_mul] using memLp_cirMovingRankProfile_pow hν hr heavy b hb 0

/-- Shift the origin to the upper endpoint of the strip. This reduces
both signs of the tilt to the contraction estimate. -/
theorem cirMovingRankProfile_increment {b c a y : ℝ}
    (hb : b ≤ a) (hc : c ≤ a) (hy : 0 ≤ y) :
    |F b y - F c y| ≤ (|b-c|/2) * |y * F a y| := by
  have shift (d : ℝ) : F d y = Real.exp (-(a-d)*y/2) * F a y := by
    unfold cirMovingRankProfile
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  have h := cirInverseTilt_increment_le_factor (sub_nonneg.mpr hb) (sub_nonneg.mpr hc) hy
  rw [show (a-b)-(a-c) = -(b-c) by ring,abs_neg] at h
  rw [shift b,shift c,←sub_mul,abs_mul,abs_mul y,abs_of_nonneg hy]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)

/-- Uniform Lipschitz constant for the rank profile under any reference
measure admitting the indicated endpoint envelope. -/
noncomputable def cirRankProfileCost {σ : Measure ℝ}
    (h : MemLp (fun y => y * F (rate/4) y) 2 σ) : ℝ :=
  ‖h.toLp _‖ / 2

include hν hr in
theorem memLp_cirRankProfileEnvelope (heavy : Bool) :
    MemLp (fun y => y * F (rate/4) y) 2 τ[heavy] := by
  simpa only [pow_one] using memLp_cirMovingRankProfile_pow hν hr heavy (rate/4) (by linarith) 1

include hν hr in
theorem memLp_cirRankProfileEnvelope_light :
    MemLp (fun y => y * F (rate/4) y) 2 γ := by
  simpa only [Bool.false_eq_true,↓reduceIte,ENNReal.ofReal_one,
    show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl,withDensity_one]
    using memLp_cirRankProfileEnvelope hν hr false

include hν hr in
theorem memLp_cirMovingRankProfile_light (b : ℝ) (hb : b < rate) :
    MemLp (F b) 2 γ := by
  simpa only [Bool.false_eq_true,↓reduceIte,ENNReal.ofReal_one,
    show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl,withDensity_one]
    using memLp_cirMovingRankProfile hν hr false b hb

theorem norm_cirMovingRankProfile_sub_le {σ : Measure ℝ}
    (hn : ∀ᵐ y ∂σ, 0 ≤ y) (h : MemLp (fun y => y * F (rate/4) y) 2 σ)
    {b c : ℝ} (hb : b ≤ rate/4) (hc : c ≤ rate/4)
    (h₁ : MemLp (F b) 2 σ) (h₂ : MemLp (F c) 2 σ) :
    ‖(h₁.sub h₂).toLp (F b-F c)‖ ≤ |b-c| * cirRankProfileCost h := by
  unfold cirRankProfileCost
  rw [←mul_div_assoc,←div_mul_eq_mul_div]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hn,(h₁.sub h₂).coeFn_toLp,h.coeFn_toLp] with y hy hs he
  rw [hs,he,Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
  exact cirMovingRankProfile_increment hb hc hy

end DufetelleMath.MathematicalFinance
