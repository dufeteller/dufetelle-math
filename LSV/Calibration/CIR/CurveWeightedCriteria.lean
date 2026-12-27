/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveCriticalMotion

/-!
# French Theorem 3 for arbitrary calibrated weak laws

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
  {K : ℝ≥0}
def criticalSlope (P : Parameters) (G : Cylinder → ℝ) (C : ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  gain P C n * slopeField (gate n) G z

theorem Energy.critical_control (h : L.Energy .price .weighted G) (hc : 1 ≤ C)
    (hh : ∀ᵐ z ∂S.area, L.Critical C z) (hn : 0 < n)
    (hs : massConstant P C * step n^2 ≤ 1/2) :
    L.Control S (radius n) (criticalSlope P G C n) := by
  have ha := gate_measurable n
  have hp := fun y hy => (gate_bounds n (y := y) hy).1
  have hg := gain_nonneg P hc n
  have hi := h.gate_integrable S n
  refine ⟨measurable_const.mul (slopeField_measurable ha h.weak.measurable),
    fun _ => mul_nonneg hg (slopeField_nonneg hp _ _),hi.integral_prod_left.const_mul _,?_⟩
  let R (z : ℝ × ℝ) := L.Critical C z ∧ L.AtPrice G z ∧ L.validLine S G z.1 ∧
    Integrable (fun w : ℝ × ℝ => gate n w.2 * G ((z.1,w.1),w.2)^2) (S.space.prod ray)
  refine ⟨R,?_,?_⟩
  · exact hh.and ((h.at_price S).and (Measure.quasiMeasurePreserving_fst.ae
      ((h.valid S).and (price_slices hi))))
  intro t x u hx hu ax au
  obtain ⟨hv,he⟩ := validLine.increment_cost ax.2.2.1 hx.2 hu.2 ax.2.1 au.2.1 ha hp ax.2.2.2
  refine ((critical_contraction ax.1 au.1 hn hs hv).trans
    (mul_le_mul_of_nonneg_left he hg)).trans_eq ?_
  unfold criticalSlope
  rw [Strip.line_scale,mul_left_comm]

theorem Energy.critical_decay (h : L.Energy .price .weighted G) (S : Strip D) (B C : ℝ) :
    Tendsto (fun n => step n^4 * slopeBudget P S B (radius n) (criticalSlope P G C n))
      atTop (𝓝 0) := by
  have ht := (step_limit.pow 4).add (((h.gate_decay S).const_mul
    (18*C*(1+bonus P.ν)^2) |>.add (step_limit.mul_const
      (S.area.real univ * (1+bonus P.ν)))).const_mul (6*B))
  norm_num at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [slopeBudget,criticalSlope,integral_const_mul]
  unfold gain overhead radius
  have := step_pos n
  field_simp

theorem critical_loss_bound (hh : ∀ᵐ z ∂S.area, L.Critical C z) :
    ∃ A : ℝ, ∀ n > 0, (∫ z, L.lossDensity (radius n) z ∂S.area) ≤ A*step n^4 := by
  obtain ⟨l,b,_,_,hq⟩ := F.prices S
  refine ⟨S.area.real univ*b*(massConstant P C)^2,fun n hn => ?_⟩
  refine (integral_mono_ae (L.loss_integrable S (radius n))
    (integrable_const (b*(massConstant P C * step n^2)^2)) ?_).trans_eq ?_
  · filter_upwards [hh,S.ae] with z hz hs
    exact (hz.loss hn).trans (mul_le_mul_of_nonneg_right (hq z hs).2 (sq_nonneg _))
  rw [integral_const,smul_eq_mul]
  ring

theorem ConditionalDecay.small_cuts (h : L.ConditionalDecay S) (hg : L.Energy .price .weighted G) :
    L.SmallCuts S := by
  obtain ⟨C,hc,hh⟩ := h.critical
  obtain ⟨A,ha⟩ := critical_loss_bound hh
  intro B hb ε he
  have ht := (hg.critical_decay S B C).const_mul (3*B*A)
  rw [mul_zero] at ht
  obtain ⟨n,hn,hs,hp⟩ := ((eventually_gt_atTop 0).and
    ((half_retained P C).and (ht.eventually (gt_mem_nhds he)))).exists
  have hw := hg.critical_control hc hh hn hs
  refine ⟨radius n,radius_pos n,_,hw,?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha n hn)
    (by positivity : 0 ≤ 3*B)) (hw.budget_nonneg hb (radius_pos n))).trans ?_
  refine le_trans (le_of_eq ?_) (le_of_lt hp)
  ring

open LSV.Interval.Clock

/-- Under weighted energy, the sequence in (C) and the exponent in (8.5) may
depend on the strip. Each strip can use either condition. The comparison also
covers other calibrated laws having this same conditional mean. -/
theorem theorem_three.{u} {Q : ProbabilityMeasure (Paths D.T)}
    (hs : L.WeakSolution Q) (hr : D.Spatial K) (he : StripEnergy D P F.q.q L.p .weighted)
    (hc : ∀ S : Strip D, L.MassCompensation S ∨ L.ConditionalDecay S) (c : Convention D) :
    FixedUniqueness.{u} L Q c := by
  obtain ⟨G,hg⟩ := L.energy_fields he .price
  refine fixed_approximation hs fun S => SmallCuts.approximation ?_ hr c
  exact (hc S).elim (fun h => h.small_cuts hg) (fun h => h.small_cuts hg)

end
end LSV.Calibration.CIR.Reference.Curve
