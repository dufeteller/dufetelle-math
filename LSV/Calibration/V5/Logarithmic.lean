/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Restoration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The logarithmic example of Remark 2

Verification of the scalar bounds, the common price scale, the nonuniform
correlation gap, the Lyapunov inequality and the relative power estimates.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.V5.Logarithmic
noncomputable section

def a (x : ℝ) := 1 + min |x| 1
def D (y : ℝ) := 1 + log (1 + y^2)
def U (y : ℝ) := D y + log (1 + 1/y)
def R (y : ℝ) := U y + 1/y^2
def rho (y : ℝ) := 1 - (√(D y))⁻¹
def gap (y : ℝ) := 1 - |rho y|
def oscillation (x y : ℝ) := 2 + sin x * sin y / 2

theorem scalar (x z : ℝ) : a x ∈ Icc (1:ℝ) 2 ∧ |a x - a z| ≤ |x-z| := by
  have h := abs_sub_abs_le_abs_sub x z
  have h' := abs_sub_abs_le_abs_sub z x
  rw [abs_sub_comm z x] at h'
  unfold a
  rw [mem_Icc,abs_le]
  have := abs_nonneg x
  have := abs_nonneg (x-z)
  rcases le_total |x| 1 with hx|hx <;> rcases le_total |z| 1 with hz|hz <;>
    simp only [min_eq_left,min_eq_right,hx,hz] <;> grind

/-- The factor common to all y, before taking the geometric mean. -/
def scale : Scale where
  c z := exp (-z.2^2) * (if 0 < z.2 then 2 else 1)
  borel := by
    refine Measurable.mul (by fun_prop) ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      measurable_const measurable_const
  positive z := by split <;> positivity

theorem scale_bound (z : ℝ × ℝ) : scale.c z ≤ 2 := by
  have h : exp (-z.2^2) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  change exp _ * (if _ then _ else _) ≤ _
  split <;> linarith

def V (x y : ℝ) := scale.c (0,x) * oscillation x y

theorem oscillation_bounds (x y : ℝ) : oscillation x y ∈ Icc (3/2:ℝ) (5/2) := by
  have h := mul_le_mul (abs_sin_le_one x) (abs_sin_le_one y) (abs_nonneg _) zero_le_one
  rw [← abs_mul,abs_le] at h
  unfold oscillation
  constructor <;> linarith

theorem ratio (x y z : ℝ) : V x y / V x z ∈ Ioc (0:ℝ) 2 := by
  have h := oscillation_bounds x y
  have h' := oscillation_bounds x z
  rw [mem_Icc] at h h'
  have hz : 0 < oscillation x z := by linarith
  unfold V
  rw [mul_div_mul_left _ _ (scale.positive _).ne']
  exact ⟨div_pos (by linarith) hz,(div_le_iff₀ hz).mpr (by linarith)⟩

theorem D_lower (y : ℝ) : 1 ≤ D y :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

theorem D_le_U {y : ℝ} (hy : 0 < y) : D y ≤ U y :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem D_le_R {y : ℝ} (hy : 0 < y) : D y ≤ R y :=
  (D_le_U hy).trans (le_add_of_nonneg_right (by positivity))

theorem sqrt_lower (y : ℝ) : 1 ≤ √(D y) := by
  simpa using sqrt_le_sqrt (D_lower y)

theorem rho_bounds (y : ℝ) : rho y ∈ Ico (0:ℝ) 1 := by
  have h := sqrt_lower y
  have hp : 0 < √(D y) := by linarith
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h),sub_lt_self _ (by positivity)⟩

theorem gap_eq (y : ℝ) : gap y = (√(D y))⁻¹ := by
  rw [gap,abs_of_nonneg (rho_bounds y).1,rho,sub_sub_cancel]

theorem no_uniform_gap {r : ℝ} (hr : r < 1) : ∃ y > 0, r < |rho y| := by
  let k := (1-r)⁻¹
  let y := exp (k^2)
  have hy : 1 ≤ y := one_le_exp (sq_nonneg _)
  have hp : 0 < y := exp_pos _
  have h : k^2 < D y := by
    have hl := log_le_log hp (show y ≤ 1+y^2 by nlinarith)
    rw [show log y = k^2 from log_exp _] at hl
    unfold D
    linarith
  have hs : k < √(D y) := lt_sqrt_of_sq_lt h
  have h' := inv_lt_inv₀ (lt_of_le_of_lt (by positivity) hs) (show 0 < k by
    unfold k
    exact inv_pos.mpr (by linarith))
  have hi := h'.mpr hs
  unfold k at hi
  rw [inv_inv] at hi
  refine ⟨y,hp,?_⟩
  rw [abs_of_nonneg (rho_bounds y).1, rho]
  linarith

theorem power_gap {y β : ℝ} (hy : 0 < y) (hb : β ≤ 2) :
    (√(D y))^β ≤ R y := by
  refine (rpow_le_rpow_of_exponent_le (sqrt_lower y) hb).trans ?_
  rw [rpow_two,sq_sqrt (zero_le_one.trans (D_lower y))]
  exact D_le_R hy

/-- Both terms of (7), with the gap evaluated at the correct draw. -/
theorem powers {x y z β : ℝ} (hy : 0 < y) (hz : 0 < z) (hb : 1 < β) (hb' : β < 2) :
    gap y ^ (-β) + (V x y / V x z / gap z)^β ≤ 4 * (R y + R z) := by
  rw [gap_eq,gap_eq,div_inv_eq_mul,inv_rpow (sqrt_nonneg _),rpow_neg (sqrt_nonneg _),inv_inv]
  have h := ratio x y z
  have he : (V x y / V x z)^β ≤ 4 := by
    refine (rpow_le_rpow h.1.le h.2 (by linarith)).trans ?_
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb'.le).trans
      (by rw [rpow_two]; norm_num)
  rw [mul_rpow h.1.le (sqrt_nonneg _)]
  have hw := mul_le_mul he (power_gap hz hb'.le) (by positivity) (by norm_num)
  linarith [power_gap hy hb'.le,D_lower y,D_le_R hy]

theorem integrable_potential : IntegrableOn (fun y => exp (-U y)) (Ioi (0:ℝ)) := by
  refine integrable_inv_one_add_sq.integrableOn.mono' (by
    unfold U D
    exact (by fun_prop : Measurable (fun y : ℝ =>
      exp (-(1 + log (1 + y^2) + log (1 + 1/y))))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_of_nonneg (exp_pos _).le,exp_neg]
  exact one_div_le_one_div_of_le (by positivity : 0 < 1+y^2)
    ((Real.log_le_iff_le_exp (by positivity)).mp
      ((le_add_of_nonneg_left zero_le_one).trans (D_le_U hy))) |>.trans_eq (one_div _)
    |> fun h => by simpa only [one_div] using h

def first (y : ℝ) := 2*y / (1+y^2) - 1/y + 1/(1+y)
def second (y : ℝ) := 2*(1-y^2)/(1+y^2)^2 + 1/y^2 - 1/(1+y)^2

theorem derivative {y : ℝ} (hy : 0 < y) : HasDerivAt U (first y) y := by
  have g : HasDerivAt (fun z : ℝ => 1 + z^2) (2*y) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_add (1:ℝ)
  have f := ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id' y) hy.ne').const_add (1:ℝ)
  have h := ((g.log (by positivity)).const_add (1:ℝ)).add (f.log (by change 1 + 1/y ≠ 0; positivity))
  convert h using 1
  · rfl
  simp only [Pi.div_apply]
  unfold first
  field_simp
  ring

theorem derivative' {y : ℝ} (hy : 0 < y) : HasDerivAt first (second y) y := by
  have g : HasDerivAt (fun z : ℝ => 1 + z^2) (2*y) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_add (1:ℝ)
  have c := hasDerivAt_const y (1:ℝ)
  have f := hasDerivAt_id' y
  have h := ((((f.const_mul 2).div g (by positivity)).sub
    (c.div f hy.ne')).add (c.div (f.const_add (1:ℝ)) (by positivity)))
  convert h using 1
  · rfl
  unfold second
  field_simp
  ring

theorem lyapunov {y : ℝ} (hy : 0 < y) : 2/y*first y + second y/2 + R y ≤ 8*U y := by
  have he : 2/y*first y + second y/2 + R y =
      U y + 4/(1+y^2) + (1-y^2)/(1+y^2)^2 - 1/(2*y^2) +
        2/(y*(1+y)) - 1/(2*(1+y)^2) := by
    unfold first second R
    field_simp
    ring
  have h₁ : 4/(1+y^2) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h₂ : (1-y^2)/(1+y^2)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (y^2)]
  have h₃ : 2/(y*(1+y)) ≤ 2/y := by gcongr; nlinarith
  have h₄ : 2/y ≤ 2 + 1/(2*y^2) := by field_simp; nlinarith [sq_nonneg (2*y-1)]
  linarith [D_lower y,D_le_U hy,show 0 < 1/(2*(1+y)^2) by positivity]

/-- No factor value gives the positive price-uniform anchor of the older model. -/
theorem no_anchor (y : ℝ) {a₀ : ℝ} (ha : 0 < a₀) : ∃ x, V x y < a₀ := by
  let x := -(1+|log (a₀/3)|)
  have he : -x^2 < log (a₀/3) := by
    unfold x
    nlinarith [neg_le_abs (log (a₀/3)),abs_nonneg (log (a₀/3)),
      sq_nonneg |log (a₀/3)|]
  have h := (exp_lt_exp.mpr he).trans_eq (exp_log (by positivity))
  have hs : scale.c (0,x) = exp (-x^2) := by
    simp [scale,show ¬ 0 < x by unfold x; linarith [abs_nonneg (log (a₀/3))]]
  refine ⟨x,?_⟩
  rw [V,hs]
  nlinarith [(oscillation_bounds x y).2,exp_pos (-x^2)]

theorem drift_cost {y : ℝ} (hy : 0 < y) : (1 + 1/y^2) / gap y ≤ 3 * R y := by
  have hd := D_lower y
  have hU := D_le_U hy
  have hs := sqrt_lower y
  have he := sq_sqrt (zero_le_one.trans hd)
  have hl : D y ≤ 1 + y^2 := by
    unfold D
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+y^2)]
  have h₁ : √(D y) ≤ D y := by nlinarith
  have h₂ : (1/y^2)*√(D y) ≤ 1/y^2 + 1 := by
    field_simp
    linarith
  rw [gap_eq,div_inv_eq_mul,R]
  linarith [show 0 ≤ 1/y^2 by positivity]

/-- The nonuniform weight in the derivative part of (10) is affordable
with just a logarithmic moment at infinity. -/
theorem derivative_cost {x y z l k : ℝ} (hy : 0 < y) (hl : |l| ≤ 1) (hk : |k| ≤ 2) :
    ((2/y)^2 + k^2 + V x y / V x z * l^2) / gap y ≤ 18 * R y := by
  have ho : 0 < gap y := by rw [gap,abs_of_nonneg (rho_bounds y).1]; exact sub_pos.mpr (rho_bounds y).2
  have h := (ratio x y z).2
  have hl' : l^2 ≤ 1 := by nlinarith [sq_abs l,abs_nonneg l]
  have hk' : k^2 ≤ 4 := by nlinarith [sq_abs k,abs_nonneg k]
  have h' := mul_le_mul h hl' (sq_nonneg _) (by norm_num)
  refine le_trans (b := 6 * ((1+1/y^2) / gap y)) ?_ (by linarith [drift_cost hy])
  rw [← mul_div_assoc,div_pow]
  exact div_le_div_of_nonneg_right (by
    rw [show (2:ℝ)^2/y^2 = 4*(1/y^2) by ring]
    linarith [show 0 ≤ 1/y^2 by positivity]) ho.le

theorem growth {y : ℝ} (hy : 0 < y) :
    (|2/y| + 1)^((3:ℝ)/2) ≤ 8*R y := by
  rw [abs_of_pos (by positivity : 0 < 2/y)]
  refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (by positivity : 0 ≤ 2/y))
    (by norm_num : (3:ℝ)/2 ≤ 2)).trans ?_
  rw [rpow_two,R]
  have hu := (D_lower y).trans (D_le_U hy)
  have he : (2/y)^2 = 4*(1/y^2) := by rw [div_pow]; ring
  nlinarith [sq_nonneg (2/y-1)]

end
end LSV.Calibration.V5.Logarithmic
