/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Subdivision

/-!
# A local excess functional for the parabolic John–Nirenberg estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {p K : ℝ} {g : Field} {z : Pt} {r : ℝ}

def threshold (K p : ℝ) := K+1+2^(p-1)*(K+2)
def cap (K p : ℝ) := (18*threshold K p)^(p/2)
def power (p : ℝ) (g : Field) (b : ℝ) : Field := fun w => |g w-b|^p
def expense (p K : ℝ) (g : Field) (b : ℝ) : Field :=
  fun w => power p g b w - cap K p * ((g w-b)^2+1)

theorem threshold_le (hK : 0 ≤ K) (p : ℝ) : K+1 ≤ threshold K p :=
  le_add_of_nonneg_right (by positivity)

theorem cap_ge (hK : 0 ≤ K) (hp : 1 ≤ p) : 1 ≤ cap K p :=
  Real.one_le_rpow (by linarith [threshold_le hK p]) (by linarith)

theorem expense_cont (hg : Continuous g) (hp : 1 ≤ p) (K b : ℝ) :
    Continuous (expense p K g b) := by
  have hc : Continuous (fun w => |g w-b|^p) :=
    (hg.sub continuous_const).abs.rpow_const (fun _ => Or.inr (by linarith))
  exact hc.sub (continuous_const.mul (((hg.sub continuous_const).pow 2).add continuous_const))

theorem power_cont (hg : Continuous g) (hp : 1 ≤ p) (b : ℝ) :
    Continuous (power p g b) :=
  (hg.sub continuous_const).abs.rpow_const (fun _ => Or.inr (by linarith))

theorem expense_integral (hg : Continuous g) (hp : 1 ≤ p) (K b : ℝ) (z : Pt) (r : ℝ) :
    (∫ w in rect z r, expense p K g b w) =
      (∫ w in rect z r, power p g b w) - cap K p *
        (localCost z r (centered b g) + volume.real (rect z r)) := by
  have hi := ((hg.sub (continuous_const (y := b))).pow 2).continuousOn.integrableOn_compact
    (μ := volume) (rect_compact z r)
  have hc := (power_cont hg hp b).continuousOn.integrableOn_compact (μ := volume) (rect_compact z r)
  have : IsFiniteMeasure (volume.restrict (rect z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z r).measure_lt_top⟩
  have ht := integrable_const (μ := volume.restrict (rect z r)) (1:ℝ)
  unfold expense
  erw [integral_sub hc ((hi.fun_add ht).const_mul _),integral_const_mul,
    integral_add hi ht,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem point_control {x : ℝ} (hg : Continuous g) (hp : 1 ≤ p) (hr : 0 < r)
    {b : ℝ} (h : localCost z r (centered b g) ≤ 8*threshold K p * volume.real (rect z r))
    (h' : (∫ w in rect z r, (g w-x)^2) ≤ threshold K p * volume.real (rect z r)) :
    |x-b|^p ≤ cap K p := by
  have hi (y : ℝ) : IntegrableOn (fun w => (g w-y)^2) (rect z r) :=
    ((hg.sub continuous_const).pow 2).continuousOn.integrableOn_compact (rect_compact z r)
  have : IsFiniteMeasure (volume.restrict (rect z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z r).measure_lt_top⟩
  have he := integral_mono_ae (integrable_const ((x-b)^2)) (((hi b).fun_add (hi x)).const_mul 2)
    (ae_of_all _ fun w => show (x-b)^2 ≤ 2*((g w-b)^2+(g w-x)^2) by
      nlinarith only [sq_nonneg (2*g w-b-x)])
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add (hi b) (hi x)] at he
  have hv : 0 < volume.real (rect z r) := by rw [rect_measure z hr]; positivity
  have hs : (x-b)^2 ≤ 18*threshold K p := by
    apply le_of_mul_le_mul_left _ hv
    unfold localCost centered at h
    linarith only [h,h',he]
  rw [show |x-b|^p = ((x-b)^2)^(p/2) by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  exact Real.rpow_le_rpow (sq_nonneg _) hs (by linarith)

def Excess (p K : ℝ) (g : Field) (z : Pt) (r : ℝ) : Prop :=
  ∃ b : ℝ, localCost z r (centered b g) ≤ threshold K p * volume.real (rect z r) ∧
    0 < ∫ w in rect z r, expense p K g b w

theorem power_shift (hp : 1 ≤ p) {b c : ℝ} (hc : |c-b|^p ≤ cap K p) (g : Field) (w : Pt) :
    power p g b w ≤ 2^(p-1) * (power p g c w + cap K p) := by
  have ha : |g w-b| ≤ |g w-c| + |c-b| := abs_sub_le _ _ _
  refine (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith : 0 ≤ p)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hc (power p g c w))
    (by positivity : 0 ≤ (2:ℝ)^(p-1)))
  unfold power
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨|g w-c|,abs_nonneg _⟩ : NNReal)
    (⟨|c-b|,abs_nonneg _⟩ : NNReal) hp

theorem change_center (hg : Continuous g) (hp : 1 ≤ p) (hK : 0 ≤ K) (hr : 0 < r)
    {b c : ℝ}
    (h : localCost z r (centered b g) ≤ 8*threshold K p * volume.real (rect z r))
    (hh : threshold K p * volume.real (rect z r) < localCost z r (centered b g))
    (h' : localCost z r (centered c g) ≤ K * volume.real (rect z r))
    (he : 0 < ∫ w in rect z r, expense p K g b w) : Excess p K g z r := by
  have h₀ : K ≤ threshold K p := by linarith [threshold_le hK p]
  have h₁ := h'.trans (mul_le_mul_of_nonneg_right h₀ measureReal_nonneg)
  have hc := point_control (x := c) hg hp hr h h₁
  refine ⟨c,h₁,?_⟩
  have hi (y : ℝ) := (power_cont hg hp y).continuousOn.integrableOn_compact
    (μ := volume) (rect_compact z r)
  have : IsFiniteMeasure (volume.restrict (rect z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z r).measure_lt_top⟩
  have hu := integral_mono_ae (hi b)
    (((hi c).fun_add (integrable_const (cap K p))).const_mul (2^(p-1)))
    (ae_of_all _ (power_shift hp hc g))
  rw [integral_const_mul,integral_add (hi c) (integrable_const _),setIntegral_const,
    smul_eq_mul] at hu
  rw [expense_integral hg hp] at he ⊢
  by_contra! hbad
  have hD := zero_le_one.trans (cap_ge hK hp)
  have ht := mul_le_mul_of_nonneg_left h' hD
  have h₂ : (∫ w in rect z r, power p g c w) + volume.real (rect z r) * cap K p ≤
      cap K p * ((K+2)*volume.real (rect z r)) := by linarith only [ht,hbad]
  have h₃ := hu.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left hh.le hD
  have h₅ := mul_nonneg (mul_nonneg hD (add_nonneg hK (by norm_num : (0:ℝ) ≤ 2)))
    (measureReal_nonneg (μ := volume) (s := rect z r))
  unfold threshold at h₄
  linarith only [h₃,h₄,he,h₅]

end
end LSV.Calibration.V5.Parabolic
