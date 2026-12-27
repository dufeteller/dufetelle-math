/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Logarithmic
import LSV.Calibration.V5.Hypotheses

/-!
# Realizing the V5 data, target and potential in Remark 2

The constants below are uniform over all horizons. The exponent in
the Lyapunov envelope is two. No moment of order two is involved.
-/

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5.Logarithmic
noncomputable section

variable {T : ℝ} (hT : 0 < T)

def data : Data where
  T := T
  T_pos := hT
  I := Ioi 0
  isOpen := isOpen_Ioi
  interval := inferInstance
  left := 1
  right := 2
  lt := by norm_num
  segment := fun _ h => zero_lt_one.trans_le h.1
  a w := a w.2
  b w := 2/w.2.2
  eta _ := 1
  V w := V w.2.1 w.2.2
  rho w := rho w.2.2
  ma := by unfold a; fun_prop
  mb := by fun_prop
  meta' := measurable_const
  mV := by
    unfold V oscillation
    exact (scale.borel.comp (measurable_const.prodMk (measurable_fst.comp measurable_snd))).mul (by fun_prop)
  mrho := by unfold rho D; fun_prop
  eta_pos := fun _ _ _ _ _ => zero_lt_one
  V_pos := fun _ _ x y _ => mul_pos (scale.positive _)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/2) (oscillation_bounds x y).1)
  correlation := fun _ _ _ y _ => by
    rw [abs_of_nonneg (rho_bounds y).1]
    exact (rho_bounds y).2

def target : Target (data hT) where
  amin := 1
  amax := 2
  K := 1
  amin_pos := zero_lt_one
  bounds := fun _ _ x => (scalar x x).1
  lip := fun _ _ x z => by rw [one_mul]; exact (scalar x z).2

theorem exp_bounds {y : ℝ} (hy : 0 < y) : 1+1/y ≤ exp (U y) ∧ 1+y^2 ≤ exp (U y) := by
  constructor
  · rw [← log_le_iff_le_exp (by positivity)]
    exact le_add_of_nonneg_left (zero_le_one.trans (D_lower y))
  · rw [← log_le_iff_le_exp (by positivity)]
    exact (le_add_of_nonneg_left zero_le_one).trans (D_le_U hy)

theorem sublevels (N : ℝ) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧ ∀ y > 0, U y ≤ N → y ∈ K := by
  refine ⟨Icc (exp N)⁻¹ (exp N),isCompact_Icc,
    fun _ h => (inv_pos.mpr (exp_pos _)).trans_le h.1,?_⟩
  intro y hy hu
  obtain ⟨h,h'⟩ := exp_bounds hy
  have he := exp_le_exp.mpr hu
  refine ⟨(inv_le_comm₀ (exp_pos _) hy).mpr ?_,by nlinarith⟩
  rw [← one_div]
  linarith

theorem envelope {y : ℝ} (hy : 0 < y) :
    1 + R y + U y + |first y| + |second y| ≤ 12 * exp (2*U y) := by
  have hu := (D_lower y).trans (D_le_U hy)
  have he := add_one_le_exp (2*U y)
  have hi : 1/y^2 ≤ exp (2*U y) := by
    rw [two_mul,exp_add,← sq,← one_pow 2, ← div_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [(exp_bounds hy).1]) _
  have hl : 1/y ≤ exp (2*U y) := by nlinarith [sq_nonneg (1/y-1),div_pow (1:ℝ) y 2]
  have h₁ : 2*y / (1+y^2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (y-1)]
  have h₂ : 1 / (1+y) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₃ : |first y| ≤ 2 + 1/y := by
    rw [first,abs_le]
    constructor <;> linarith [show 0 ≤ 2*y/(1+y^2) by positivity,
      show 0 ≤ 1/y by positivity,show 0 ≤ 1/(1+y) by positivity]
  have h₄ : |2*(1-y^2)/(1+y^2)^2| ≤ 2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+y^2)^2),div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith [sq_nonneg (y^2)]
  have h₅ : 1/(1+y)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h₆ : |second y| ≤ 3 + 1/y^2 := by
    rw [second,abs_le]
    rw [abs_le] at h₄
    constructor <;> linarith [show 0 ≤ 1/y^2 by positivity,
      show 0 ≤ 1/(1+y)^2 by positivity]
  rw [R]
  linarith

def potential : Potential (data hT) where
  U w := U w.2
  Ut _ := 0
  Uy w := first w.2
  Uyy w := second w.2
  R w := R w.2
  mU := by unfold U D; fun_prop
  mt := measurable_const
  my := by unfold first; fun_prop
  myy := by unfold second; fun_prop
  mR := by unfold R U D; fun_prop
  continuous := by
    intro f hf w hw
    have hy : 0 < w.2 := hw.2
    apply ContinuousAt.continuousWithinAt
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · unfold U D
      fun_prop (disch := positivity)
    · exact continuousAt_const
    · unfold first
      fun_prop (disch := positivity)
    · unfold second
      fun_prop (disch := positivity)
  dt := fun t _ y _ => (hasDerivAt_const t (U y)).hasDerivWithinAt
  dy := fun _ _ _ hy => derivative hy
  dyy := fun _ _ _ hy => derivative' hy
  C := 8
  C_pos := by norm_num
  lower := fun _ _ y hy => (D_lower y).trans (D_le_U hy)
  upper := fun _ _ y _ => le_add_of_nonneg_right (by positivity)
  drift := by
    intro t ht x y hy
    change 0 + (2/y)*first y + 1^2/2*second y + R y ≤ 8*U y
    linarith [lyapunov (y := y) hy]
  proper := by
    intro N
    obtain ⟨K,hK,hs,hh⟩ := sublevels N
    exact ⟨K,hK,hs,fun _ _ y hy => hh y hy⟩
  rate := 1
  rate_pos := zero_lt_one
  G y := exp (-U y)
  integrable := integrable_potential
  majorant := fun _ _ _ _ => by simp
  alpha := 2
  alpha_pos := by norm_num
  envelope := ⟨12,by norm_num,fun _ _ y hy => by simpa using envelope (y := y) hy⟩

/-- The extra correlation requirement used by the earlier existence
construction fails for these actual coefficients. -/
theorem beyond_uniform : ¬ ∃ r : ℝ, r < 1 ∧ ∀ t ∈ Icc 0 T, ∀ x : ℝ,
    ∀ y ∈ (data hT).I, |(data hT).rho (t,x,y)| ≤ r := by
  rintro ⟨r,hr,h⟩
  obtain ⟨y,hy,hh⟩ := no_uniform_gap hr
  exact hh.not_ge (h 0 (left_mem_Icc.mpr hT.le) 0 y hy)

/-- The actual geometric normalization in (8) meets the scale test (9)
for every scalar price law. -/
theorem geometric_scale_bound (z : ℝ × ℝ) : (data hT).scale.c z ≤ 5 := by
  have hp (y : ℝ) : 0 < V z.2 y :=
    mul_pos (scale.positive _) ((by norm_num : (0:ℝ) < 3/2).trans_le
      (oscillation_bounds _ _).1)
  have hc : Continuous (fun y => V z.2 y) := by
    unfold V oscillation
    fun_prop
  have hi : IntegrableOn (fun y => log (V z.2 y)) (Icc (1:ℝ) 2) :=
    (hc.log (fun y => (hp y).ne')).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (1:ℝ)) (b := 2))
  have hv : volume (Icc (1:ℝ) 2) ≠ 0 := by
    rw [Real.volume_Icc]
    norm_num
  obtain ⟨y,_,hy⟩ := exists_setAverage_le hv isCompact_Icc.measure_lt_top.ne hi
  refine ((exp_le_exp.mpr hy).trans_eq (exp_log (hp y))).trans ?_
  rw [V]
  exact (mul_le_mul (scale_bound _) (oscillation_bounds _ _).2
    ((by norm_num : (0:ℝ) ≤ 3/2).trans (oscillation_bounds _ _).1)
    (by norm_num)).trans (by norm_num)

theorem scale_test (h : ℝ) (hh : 1 < h) (Q : ProbabilityMeasure ℝ) (t : ℝ) :
    Integrable (fun x => |(data hT).scale.c (t,x)|^conjExponent h) (Q : Measure ℝ) :=
  (data hT).scale.integrable_of_bounded (geometric_scale_bound hT) (Q : Measure ℝ) t
    (Real.HolderConjugate.conjExponent hh).symm.pos.le

end
end LSV.Calibration.V5.Logarithmic
