/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The shrinking-band estimate for comparison at a fixed law

Section 9.2 uses a convolution by a short interval. Jensen on the interval
and Tonelli give its exact power of the width. This argument needs only a
local L^r bound after extending the derivative by zero.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.V5
noncomputable section

def oscillation (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  min 1 (∫ y in Icc (x-a) (x+a), |g y|)

private theorem local_oscillation {a r : ℝ} (ha : 0 < a) (hr : 1 < r) (hr' : r ≤ 2)
    {g : ℝ → ℝ} (hi : Integrable g) (hp : Integrable (fun y => |g y|^r)) (x : ℝ) :
    oscillation a g x ^ 2 ≤
      (2*a)^(r-1) * ∫ y in Icc (x-a) (x+a), |g y|^r := by
  let J := Icc (x-a) (x+a)
  have he : x+a-(x-a) = 2*a := by ring
  have hm : (volume.restrict J).real univ = 2*a := by
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,he,
      ENNReal.toReal_ofReal (by positivity)]
  have : NeZero (volume.restrict J) := ⟨fun h => by
    rw [h] at hm
    simp only [Measure.real,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero] at hm
    linarith⟩
  have hu := (convexOn_rpow hr.le).map_average_le
    (continuous_rpow_const (by linarith : 0 ≤ r)).continuousOn isClosed_Ici
    (ae_of_all (volume.restrict J) fun y => show |g y| ∈ Ici (0:ℝ) from abs_nonneg (g y))
    hi.abs.integrableOn hp.integrableOn
  rw [average_eq,average_eq,hm,smul_eq_mul,smul_eq_mul,mul_rpow (by positivity)
    (integral_nonneg (fun _ => abs_nonneg _)),inv_rpow (by positivity)] at hu
  let v := ∫ y in J, |g y|
  have hv : 0 ≤ v := integral_nonneg (fun _ => abs_nonneg _)
  have hw : 0 ≤ min 1 v := le_min zero_le_one hv
  rw [oscillation,← Real.rpow_two]
  refine (rpow_le_rpow_of_exponent_ge' hw (min_le_left _ _) (by linarith) hr').trans
    ((rpow_le_rpow hw (min_le_right _ _) (by linarith : 0 ≤ r)).trans ?_)
  rw [rpow_sub (by positivity : 0 < 2*a),rpow_one,div_eq_mul_inv,mul_assoc]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2*a)^r)).mp hu

private theorem window_mass {a : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y in Icc (x-a) (x+a), f y) = ENNReal.ofReal (2*a) * ∫⁻ y, f y := by
  let H (x y : ℝ) := (Icc (x-a) (x+a)).indicator f y
  have he (x : ℝ) : (∫⁻ y in Icc (x-a) (x+a), f y) = ∫⁻ y, H x y :=
    (lintegral_indicator measurableSet_Icc _).symm
  have hm : Measurable (Function.uncurry H) := by
    let J := {z : ℝ × ℝ | z.1-a ≤ z.2 ∧ z.2 ≤ z.1+a}
    have hj : MeasurableSet J :=
      (measurableSet_le (by fun_prop) measurable_snd).inter
        (measurableSet_le measurable_snd (by fun_prop))
    exact (hf.comp measurable_snd).indicator hj
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro y
  have hy : (fun x => H x y) = (Icc (y-a) (y+a)).indicator (fun _ => f y) := by
    funext x
    have hh : y ∈ Icc (x-a) (x+a) ↔ x ∈ Icc (y-a) (y+a) := by
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    simp only [H,indicator,hh]
  rw [hy,lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    show y+a-(y-a)=2*a by ring,mul_comm]

/-- The order ε^r before division by the width ε in Itô's formula. -/
theorem oscillation_energy {a r : ℝ} (ha : 0 < a) (hr : 1 < r) (hr' : r ≤ 2)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable g)
    (hp : Integrable (fun y => |g y|^r)) :
    (∫⁻ x, ENNReal.ofReal (oscillation a g x ^ 2)) ≤
      ENNReal.ofReal ((2*a)^r) * ∫⁻ y, ENNReal.ofReal (|g y|^r) := by
  have hm : Measurable (fun y => ENNReal.ofReal (|g y|^r)) := by fun_prop
  refine le_trans (b := ∫⁻ x, ENNReal.ofReal ((2*a)^(r-1)) *
    ∫⁻ y in Icc (x-a) (x+a), ENNReal.ofReal (|g y|^r)) ?_ ?_
  · apply lintegral_mono
    intro x
    refine (ENNReal.ofReal_le_ofReal (local_oscillation ha hr hr' hi hp x)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal
      hp.integrableOn (ae_of_all _ fun _ => by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,window_mass (a := a) hm,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← Real.rpow_add_one (by positivity),sub_add_cancel]

/-- The expected local time error tends to zero after division by ε.
Here a = c ε and g is extended by zero from the compact price strip. -/
theorem oscillation_limit {T : Type*} [MeasurableSpace T] {ν : Measure T}
    {c r : ℝ} (hc : 0 < c) (hr : 1 < r) (hr' : r ≤ 2)
    {g : T → ℝ → ℝ} (hg : ∀ᵐ t ∂ν, Measurable (g t) ∧ Integrable (g t) ∧
      Integrable (fun y => |g t y|^r))
    (hf : (∫⁻ t, ∫⁻ y, ENNReal.ofReal (|g t y|^r) ∂volume ∂ν) ≠ ⊤) :
    Tendsto (fun ε : ℝ => (∫⁻ t, ∫⁻ x, ENNReal.ofReal (oscillation (c*ε) (g t) x ^ 2)
      ∂volume ∂ν).toReal / ε) (𝓝[>] 0) (𝓝 0) := by
  let M := ∫⁻ t, ∫⁻ y, ENNReal.ofReal (|g t y|^r) ∂volume ∂ν
  have ht : Tendsto (fun ε : ℝ => (2*c)^r * ε^(r-1) * M.toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have hu := (continuous_rpow_const (by linarith : 0 ≤ r-1)).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
    have hu' : Tendsto (fun ε : ℝ => ε^(r-1)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(r-1))) := hu
    simpa [Real.zero_rpow (sub_pos.mpr hr).ne'] using
      (hu'.const_mul ((2*c)^r)).mul_const M.toReal
  apply squeeze_zero' _ _ ht
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hε)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hb : (∫⁻ t, ∫⁻ x, ENNReal.ofReal (oscillation (c*ε) (g t) x ^ 2)
      ∂volume ∂ν) ≤ ENNReal.ofReal ((2*(c*ε))^r) * M := by
    unfold M
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hg.mono fun _ h =>
      oscillation_energy (mul_pos hc hε) hr hr' h.1 h.2.1 h.2.2)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← mul_assoc,
    Real.mul_rpow (by positivity) hε.le] at he
  refine (div_le_div_of_nonneg_right he hε.le).trans_eq ?_
  rw [Real.rpow_sub hε, Real.rpow_one]
  ring

end
end LSV.Calibration.V5
