/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveCriticalBound

/-!
# Critical motion of compensated square roots

The reference curve carries the physical density and the scalar price law.
No approximation sequence is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR.Reference.Curve
noncomputable section

open LSV.Interval (Cylinder)
open Physical
open Sequence.Limit (step step_pos step_limit step_succ step_le radius radius_pos
  radius_le radius_power radius_succ massConstant half_retained gate gate_bounds
  gate_measurable gate_limit gain gain_nonneg cancel_sum)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {F : Reference D P μ} {L : F.Curve} {S : Strip D}
  {G : Cylinder → ℝ} {C : ℝ} {n : ℕ} {z : ℝ × ℝ}
  {t x u : ℝ}

namespace Energy
variable (h : L.Energy .price .weighted G)

open Sequence.Limit.Energy (gate_bound)

include h
theorem gate_integrable (S : Strip D) (n : ℕ) :
    Integrable (fun z => gate n z.2 * G z^2) (S.area.prod ray) :=
  (h.price_square S).mono' (((gate_measurable n).comp measurable_snd).mul
    (h.weak.measurable.pow_const 2)).aestronglyMeasurable (gate_bound G S n)

theorem gate_decay (S : Strip D) :
    Tendsto (fun n => ∫ z, slopeField (gate n) G z ∂S.area) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := S.area.prod ray)
    (F := fun n z => gate n z.2 * G z^2) (f := fun _ => (0:ℝ))
    (fun z => Mode.weighted.w z.2 * G z^2)
    (fun n => (h.gate_integrable S n).aestronglyMeasurable)
    (h.price_square S) (gate_bound G S) (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi)] with z hz
      simpa only [zero_mul] using (gate_limit hz).mul_const (G z^2))
  rw [MeasureTheory.integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => integral_prod _ (h.gate_integrable S n))

end Energy

def pairing (L : F.Curve) (n : ℕ) (t x u v y : ℝ) :=
  multiplier P (radius n) y * L.root .price ((t,v),y) *
    (L.root .price ((t,x),y)-L.root .price ((t,u),y))

theorem increment_nonneg (L : F.Curve) (t x u : ℝ) (n : ℕ) :
    ∀ᵐ y ∂ray, 0 ≤ L.increment (gate n) t x u y :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => mul_nonneg (gate_bounds n hy).1 (sq_nonneg _)

theorem Critical.pair {v : ℝ} (h : L.Critical C (t,v)) (hn : 0 < n)
    (hs : massConstant P C * step n^2 ≤ 1/2) (hi : Integrable (L.increment (gate n) t x u) ray) :
    Integrable (L.pairing n t x u v) ray ∧
    |∫ y, L.pairing n t x u v y ∂ray| ≤
      √(gain P C n * ∫ y, L.increment (gate n) t x u y ∂ray) * L.cut (radius n) (t,v) := by
  have hm (x : ℝ) : Measurable (fun y => L.root .price ((t,x),y)) :=
    (L.root_measurable .price).comp (measurable_const.prodMk measurable_id)
  have he : Measurable (L.pairing n t x u v) :=
    ((multiplier_measurable P _).mul (hm v)).mul ((hm x).sub (hm u))
  have hp := L.increment_nonneg t x u n
  obtain ⟨hb,hc⟩ := integral_product_bound (h.toFibre.majorant_integrable n) hi
    he.aestronglyMeasurable (by
      filter_upwards [hp,h.toFibre.majorant_bound n] with y hy hh
      refine ⟨h.toFibre.majorant_nonneg n y,hy,?_⟩
      rw [pairing,mul_pow,increment,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  have hd := integral_nonneg_of_ae hp
  have hg := gain_nonneg P h.large n
  have hh : 0 ≤ L.cut (radius n) (t,v) := sqrt_nonneg _
  refine ⟨hb,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sq_abs,mul_pow,sq_sqrt (mul_nonneg hg hd)]
  exact (hc.trans (mul_le_mul_of_nonneg_right (h.majorant_total hn hs) hd)).trans_eq (by ring)

theorem critical_contraction (ax : L.Critical C (t,x)) (au : L.Critical C (t,u))
    (hn : 0 < n) (hs : massConstant P C * step n^2 ≤ 1/2)
    (hi : Integrable (L.increment (gate n) t x u) ray) :
    (L.cut (radius n) (t,x)-L.cut (radius n) (t,u))^2 ≤
      gain P C n * ∫ y, L.increment (gate n) t x u y ∂ray := by
  obtain ⟨hx,px⟩ := ax.pair hn hs hi
  obtain ⟨hu,pu⟩ := au.pair hn hs hi
  have hd := integral_nonneg_of_ae (L.increment_nonneg t x u n)
  refine cancel_sum (sqrt_nonneg _) (sqrt_nonneg _)
    (mul_nonneg (gain_nonneg P ax.large n) hd) px pu ?_
  have hr := radius_pos n
  rw [ax.toFibre.cut_square hr,au.toFibre.cut_square hr,
    ← integral_sub (ax.toFibre.cut_integrable hr) (au.toFibre.cut_integrable hr),
    ← integral_add hx hu]
  apply integral_congr_ae
  filter_upwards with y
  unfold pairing
  ring

end
end LSV.Calibration.CIR.Reference.Curve
