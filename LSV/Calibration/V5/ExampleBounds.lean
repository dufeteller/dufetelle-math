/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Example
import LSV.ConditionalDifferentiation

/-!
# Directional derivatives and the weighted bounds of Remark 2

Differentiate the oscillatory part after cancellation of the discontinuous
common scale. The mean log derivative is taken on the actual segment [1,2].
-/

open MeasureTheory Set Real
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5.Logarithmic
noncomputable section

variable {T : ℝ} (hT : 0 < T)

def slope (x y : ℝ) := (cos x * sin y / 2) / oscillation x y
def avgSlope (x : ℝ) := ∫ z in Icc (1:ℝ) 2, slope x z
def ell (x y : ℝ) := slope x y - avgSlope x
def rhoD (y : ℝ) := (2*y / (1+y^2) / (2*√(D y))) / (√(D y))^2
def mixed (x y : ℝ) := rhoD y + rho y * slope y x / 2

theorem osc_pos (x y : ℝ) : 0 < oscillation x y :=
  (by norm_num : (0:ℝ) < 3/2).trans_le (oscillation_bounds x y).1

theorem slope_bound (x y : ℝ) : |slope x y| ≤ 1/2 := by
  have hh := mul_le_mul (abs_cos_le_one x) (abs_sin_le_one y) (abs_nonneg _) zero_le_one
  rw [slope,abs_div,abs_of_pos (osc_pos _ _),abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_iff₀ (osc_pos _ _)]
  linarith [(oscillation_bounds x y).1]

theorem slope_continuous : Continuous (Function.uncurry slope) := by
  unfold Function.uncurry slope oscillation
  fun_prop (disch := intro z; exact (osc_pos z.1 z.2).ne')

theorem ell_bound (x y : ℝ) : |ell x y| ≤ 1 := by
  have h : |avgSlope x| ≤ 1/2 := by
    have hh := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Icc (1:ℝ) 2)) (f := slope x)
      (ae_of_all _ fun z => show ‖slope x z‖ ≤ 1/2 from slope_bound x z)
    norm_num [avgSlope,Measure.real,Real.volume_Icc] at hh ⊢
    exact hh
  exact (abs_sub _ _).trans (by linarith [slope_bound x y])

theorem rho_derivative (y : ℝ) : HasDerivAt rho (rhoD y) y := by
  have he : HasDerivAt (fun z : ℝ => 1 + z^2) (2*y) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_add (1:ℝ)
  have hd : HasDerivAt D (2*y / (1+y^2)) y :=
    (he.log (by positivity)).const_add 1
  have hp := zero_lt_one.trans_le (D_lower y)
  have hs := hd.sqrt hp.ne'
  have h := (hs.inv (sqrt_pos_of_pos hp).ne').const_sub 1
  convert h using 1
  · rfl
  unfold rhoD
  ring

theorem mixed_bound (x y : ℝ) : |mixed x y| ≤ 2 := by
  have hs := sqrt_lower y
  have hp := zero_lt_one.trans_le hs
  have hd : |rhoD y| ≤ 1 := by
    unfold rhoD
    rw [abs_div,abs_of_pos (by positivity : 0 < (√(D y))^2),
      abs_div,abs_of_pos (by positivity : 0 < 2*√(D y)),abs_div,
      abs_of_pos (by positivity : 0 < 1+y^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : 2*|y|/(1+y^2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_abs y,sq_nonneg (|y|-1)]
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    exact h.trans (one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith))
  unfold mixed
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_nonneg (rho_bounds y).1]
  linarith [mul_le_mul (rho_bounds y).2.le (slope_bound y x) (abs_nonneg _) zero_le_one]

theorem osc_deriv (x y : ℝ) :
    HasDerivAt (fun u => oscillation u y) (cos x * sin y / 2) x :=
  (((Real.hasDerivAt_sin x).mul_const (sin y)).div_const 2).const_add 2

theorem log_normalized (t x y : ℝ) :
    log ((data hT).normalized (t,x,y)) =
      log (oscillation x y) - ∫ z in Icc (1:ℝ) 2, log (oscillation x z) := by
  let c := scale.c (0,x)
  have hc : 0 < c := scale.positive _
  have hf : Continuous (fun z => log (oscillation x z)) :=
    (show Continuous (oscillation x) by unfold oscillation; fun_prop).log
      (fun z => (osc_pos x z).ne')
  have hi : IntegrableOn (fun z => log (oscillation x z)) (Icc (1:ℝ) 2) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  change log (c * oscillation x y / exp (⨍ z in Icc (1:ℝ) 2, log (c*oscillation x z))) = _
  rw [log_div (mul_pos hc (osc_pos _ _)).ne' (exp_pos _).ne',log_exp,setAverage_eq,smul_eq_mul]
  simp_rw [fun z => log_mul hc.ne' (osc_pos x z).ne']
  have hconst : IntegrableOn (fun _ : ℝ => log c) (Icc (1:ℝ) 2) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [integral_add hconst hi,setIntegral_const,
    smul_eq_mul]
  norm_num [Real.volume_real_Icc]

theorem ell_derivative (t x y : ℝ) :
    HasDerivAt (fun u => log ((data hT).normalized (t,u,y))) (ell x y) x := by
  have hh := hasDerivAt_integral_Icc (fun u z => log (oscillation u z)) slope 1 2 x
    (by unfold Function.uncurry oscillation; fun_prop (disch := intro z; exact (osc_pos z.1 z.2).ne'))
    slope_continuous (fun u z => (osc_deriv u z).log (osc_pos _ _).ne')
  simp_rw [log_normalized]
  exact ((osc_deriv x y).log (osc_pos _ _).ne').sub hh

theorem normalized_pos (t x y : ℝ) : 0 < (data hT).normalized (t,x,y) :=
  div_pos (mul_pos (scale.positive _) (osc_pos _ _)) ((data hT).scale.positive _)

theorem normalized_derivative (t x y : ℝ) :
    HasDerivAt (fun z => (data hT).normalized (t,x,z))
      ((data hT).normalized (t,x,y) * slope y x) y := by
  let c := scale.c (0,x)
  let a := (data hT).scale.c (t,x)
  have he (z : ℝ) : (data hT).normalized (t,x,z) = c * oscillation z x / a := by
    change c * oscillation x z / a = _
    rw [oscillation,oscillation,mul_comm (sin x)]
  simp_rw [he]
  convert ((osc_deriv y x).const_mul c).div_const a using 1
  unfold slope
  field_simp [(osc_pos y x).ne']

theorem mixed_derivative (t x y : ℝ) :
    HasDerivAt (fun z => rho z * √((data hT).normalized (t,x,z)))
      (mixed x y * √((data hT).normalized (t,x,y))) y := by
  have hp := normalized_pos hT t x y
  have hh := (rho_derivative y).mul ((normalized_derivative hT t x y).sqrt hp.ne')
  convert hh using 1
  unfold mixed
  field_simp [(sqrt_pos_of_pos hp).ne']
  rw [sq_sqrt hp.le]
  ring

private theorem section_of_bound {f g : ℝ → ℝ} (J : Set ℝ)
    (h : ∀ x, HasDerivAt f (g x) x) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, |g x| ≤ C) :
    Interval.SectionDerivative J f g := by
  have hl : LipschitzWith (⟨C,hc⟩ : ℝ≥0) f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (h x).differentiableAt)
    intro x
    rw [(h x).deriv]
    exact_mod_cast (show ‖g x‖ ≤ C from hb x)
  exact ⟨f,.rfl,fun _ _ _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
    ae_of_all _ h⟩

theorem mixed_section (t x : ℝ) :
    Interval.SectionDerivative (data hT).I
      (fun z => rho z * √((data hT).normalized (t,x,z)))
      (fun z => mixed x z * √((data hT).normalized (t,x,z))) := by
  let b := scale.c (0,x) * (5/2) / (data hT).scale.c (t,x)
  refine section_of_bound _ (mixed_derivative hT t x) (C := 2*√b) (by positivity) ?_
  intro y
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul (mixed_bound _ _) (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (oscillation_bounds x y).2 (scale.positive _).le)
    ((data hT).scale.positive _).le)) (sqrt_nonneg _) (by norm_num)

def directions : Directions (data hT) where
  l w := ell w.2.1 w.2.2
  aY _ := 0
  kY w := mixed w.2.1 w.2.2 * √((data hT).normalized w)
  ml := by
    have hm : Measurable avgSlope := (slope_continuous.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc (1:ℝ) 2))).measurable
    exact (slope_continuous.measurable.comp measurable_snd).sub
      (hm.comp (measurable_fst.comp measurable_snd))
  maY := measurable_const
  mkY := by
    refine Measurable.mul ?_ (data hT).measurable_normalized.sqrt
    unfold mixed rhoD rho slope oscillation D
    fun_prop
  logV := ae_of_all _ fun t => ae_of_all _ fun y =>
    section_of_bound _ (fun x => ell_derivative hT t x y) zero_le_one (fun x => ell_bound x y)
  factor := by
    refine ae_of_all _ fun t => ae_of_all _ fun x => ⟨?_,?_⟩
    · exact section_of_bound _ (fun y => hasDerivAt_const y ((1:ℝ)^2))
        (le_refl 0) (by simp)
    · change Interval.SectionDerivative (data hT).I
        (fun y => rho y * 1 * √((data hT).normalized (t,x,y))) _
      simp only [mul_one]
      exact mixed_section hT t x

theorem mixed_eq (t x y : ℝ) : (directions hT).mixed (t,x,y) = mixed x y :=
  mul_div_cancel_right₀ _ (sqrt_pos_of_pos (normalized_pos hT t x y)).ne'

/-- The full weighted coefficient conditions for Remark 2 with h = 3/2 and
betaMax = 2, including the derivatives of the normalized field. -/
def bounds : Bounds (potential hT) (directions hT) where
  h := 3/2
  betaMax := ↑(2:ℝ)
  one_lt := by norm_num
  lt_max := by rw [WithTop.coe_lt_coe]; norm_num
  C := 26
  positive := by norm_num
  growth := by
    rintro ⟨t,x,y⟩ hw z hz
    have hy : 0 < y := hw.2
    change (|2/y| + (1:ℝ)^2)^((3:ℝ)/2) ≤ 26*(R y+R z)
    rw [one_pow]
    linarith [growth hy,D_lower y,D_le_R hy,D_lower z,D_le_R (y := z) hz]
  entropy := by
    have hm : MeasurableSet (data hT).domain :=
      (measurable_fst measurableSet_Icc).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Ioi)
    filter_upwards [ae_restrict_mem hm] with w hw
    obtain ⟨t,x,y⟩ := w
    have hy : 0 < y := hw.2
    intro z hz
    rw [mixed_eq]
    change (|2/y| + (1:ℝ)^2)^((3:ℝ)/2) +
      (((2/y - 0/2)/1)^2 + mixed x y ^ 2 + V x y / V x z * ell x y ^ 2) / gap y ≤
        26*(R y+R z)
    rw [one_pow,zero_div,sub_zero,div_one]
    linarith [growth hy,derivative_cost (x := x) (z := z) hy (ell_bound x y)
      (mixed_bound x y),D_lower z,D_le_R (y := z) hz]
  powers := by
    intro β hb hb'
    rw [WithTop.coe_lt_coe] at hb'
    refine ⟨4,by norm_num,?_⟩
    rintro ⟨t,x,y⟩ hw z hz
    change (gap y * (1:ℝ)^2)^(-β) + (V x y / V x z / gap z)^β ≤ 4*(R y+R z)
    rw [one_pow,mul_one]
    exact powers hw.2 hz hb hb'

theorem admissible_scale (Q : ℝ → ProbabilityMeasure ℝ) :
    (bounds hT).ScaleIntegrable Q :=
  (bounds hT).scaleIntegrable_of_bounded Q (geometric_scale_bound hT)

theorem exponents {r : ℝ} : (bounds hT).Allows r ↔ 1 < r ∧ r < 4/3 := by
  rw [Bounds.allows_finite (B := bounds hT) (b := 2) rfl]
  norm_num

end
end LSV.Calibration.V5.Logarithmic
