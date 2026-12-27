/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ParabolicEnergy

/-!
# Interior L² control of a spatial derivative with a divergence source
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {m M R r : ℝ}

def cost (m M : ℝ) := 10 + (4+32*M^2)/m

theorem cost_pos (hm : 0 < m) (M : ℝ) : 0 < cost m M := by unfold cost; positivity

private theorem absorption {a w x : ℝ} (hm : 0 < m) (ha : a ∈ Icc m M)
    (hw : w^2 ≤ 1) (hx : x^2 ≤ 1) (u g F : ℝ) :
    m*w^2*g^2 - 2*((w^2*g+2*w*(-2*x)*u)*(a*g+F)) ≤
      (cost m M - 1) * (u^2+F^2) := by
  have ha' := hm.le.trans ha.1
  have h₀ : a^2 ≤ M^2 := by gcongr; exact ha.2
  have h₁ : (w*F)^2 ≤ F^2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hw
  have h₂ : (x*u)^2 ≤ u^2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hx
  have h₃ : (a*x*u)^2 ≤ M^2*u^2 := by
    rw [mul_assoc,mul_pow]
    gcongr
  have h₄ : 8*w*x*u*F ≤ 4*(u^2+F^2) := by nlinarith [sq_nonneg (w*F-x*u)]
  have he : m*w^2*g^2 - 2*((w^2*g+2*w*(-2*x)*u)*(a*g+F)) - 8*w*x*u*F ≤
      (2*F^2+32*M^2*u^2)/m := by
    rw [le_div_iff₀ hm]
    have h₅ := mul_le_mul_of_nonneg_right ha.1 (show 0 ≤ m*w^2*g^2 by positivity)
    nlinarith only [h₁,h₃,h₅,sq_nonneg (m*w*g + 2*w*F),sq_nonneg (m*w*g - 8*a*x*u)]
  have hb : (2*F^2+32*M^2*u^2)/m ≤ (4+32*M^2)/m * (u^2+F^2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hm.le
    nlinarith only [sq_nonneg u,sq_nonneg F,sq_nonneg (M*F)]
  unfold cost
  linarith [sq_nonneg u,sq_nonneg F]

def Flow.error (U : Flow) (A : Field) : Field := fun z => U.v z - A z * U.g z

theorem Flow.error_bdd (U : Flow) {A : Field} (h : Bdd A) : Bdd (U.error A) :=
  U.bv.sub (h.mul U.bg)

def guard (m R : ℝ) (z : ℝ × ℝ) := m*(z.1+R)*weight R z.2 ^ 2

theorem Flow.absorb (U : Flow) (hm : 0 < m) (hR : 0 < R) (hR' : R ≤ 1)
    {A : Field} {z : ℝ × ℝ} (ha : A z ∈ Icc m M) (hz : z ∈ box R) :
    guard m R z * U.g z ^ 2 + balance U R z ≤
      cost m M * (U.u z ^ 2 + U.error A z ^ 2) := by
  have hx : z.2^2 ≤ R^2 := sq_le_sq' hz.2.1 hz.2.2
  have h₀ : R^2 ≤ 1 := by nlinarith
  have hw : (weight R z.2)^2 ≤ 1 := by
    unfold weight
    nlinarith [sq_nonneg z.2]
  have ht : 0 ≤ z.1+R := by linarith [hz.1.1]
  have ht' : z.1+R ≤ 1 := by linarith [hz.1.2]
  have h := absorption hm ha hw (hx.trans h₀) (U.u z) (U.g z) (U.error A z)
  rw [show A z * U.g z + U.error A z = U.v z by unfold error; ring] at h
  have hc : 0 ≤ cost m M - 1 := by unfold cost; linarith [show 0 ≤ (4+32*M^2)/m by positivity]
  have hh := (mul_le_mul_of_nonneg_left h ht).trans (mul_le_of_le_one_left
    (mul_nonneg hc (add_nonneg (sq_nonneg _) (sq_nonneg _))) ht')
  unfold guard balance cross
  linarith only [hh,mul_le_of_le_one_left (sq_nonneg (U.u z)) hw,sq_nonneg (U.error A z)]

def interior (m M r R : ℝ) := cost m M / (m * (R-r) * (R^2-r^2)^2)

theorem interior_pos (hm : 0 < m) (M : ℝ) (hr : 0 < r) (hrR : r < R) :
    0 < interior m M r R := by
  have ha := cost_pos hm M
  have hb : 0 < R^2-r^2 := by nlinarith
  unfold interior
  positivity

theorem Flow.caccioppoli (U : Flow) (hm : 0 < m) (hr : 0 < r) (hrR : r < R)
    (hR : R ≤ 1) {A : Field} (hb : Bdd A) (ha : ∀ z ∈ box R, A z ∈ Icc m M) :
    energy r U.g ≤ interior m M r R * (energy R U.u + energy R (U.error A)) := by
  let c := m*(R-r)*(R^2-r^2)^2
  have hp := hr.trans hrR
  have h₀ : 0 < R^2-r^2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  have H (z : ℝ × ℝ) (hz : z ∈ box R) : 0 ≤ guard m R z := by
    have hh : 0 ≤ z.1+R := by linarith [hz.1.1]
    unfold guard
    positivity
  have H' (z : ℝ × ℝ) (hz : z ∈ box r) : c ≤ guard m R z := by
    have hx : z.2^2 ≤ r^2 := sq_le_sq' hz.2.1 hz.2.2
    have ht : 0 ≤ z.1+R := by linarith [hz.1.1]
    unfold c guard weight
    gcongr; linarith [hz.1.1]
  have hw : Continuous (guard m R) := by unfold guard weight; fun_prop
  have hi := U.bg.sq.integrable_weight hw R
  have hu := U.bu.sq.on_box R
  have he := (U.error_bdd hb).sq.on_box R
  have hf := U.integrable_balance R
  have hl := integral_mono_ae (hi.fun_add hf) ((hu.fun_add he).const_mul (cost m M))
    ((ae_restrict_mem (box_compact R).measurableSet).mono fun z hz => U.absorb hm hp hR (ha z hz) hz)
  rw [integral_add hi hf,integral_const_mul,integral_add hu he] at hl
  have hs := setIntegral_mono_set hi ((ae_restrict_mem (box_compact R).measurableSet).mono
    fun z hz => mul_nonneg (H z hz) (sq_nonneg _))
    (s := box r) (ae_of_all _ fun _ hz => box_mono hrR.le hz)
  have hc' := integral_mono_ae ((U.bg.sq.on_box r).const_mul c)
    (hi.mono_set (box_mono hrR.le)) ((ae_restrict_mem (box_compact r).measurableSet).mono
      fun z hz => mul_le_mul_of_nonneg_right (H' z hz) (sq_nonneg _))
  rw [integral_const_mul] at hc'
  rw [interior,div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
  exact ((hc'.trans hs).trans (le_add_of_nonneg_right (U.energy_balance hp hR))).trans hl

end
end LSV.Calibration.V5.Parabolic
