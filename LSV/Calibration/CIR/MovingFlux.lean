/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingTest

/-!
# Integration by parts in the regularized continuity equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable {b : Field} {s : ℝ}


include hQ in
theorem Probe.flux (hf : Probe d.T f g b) (hs : s ∈ Icc 0 d.T) (hδ : 0 < δ) :
    (∫ z, rate H Q δ z*f z ∂plane s) =
      -(∫ z, smoothed Q (Score.J d q) δ z*b z ∂plane s)/2 := by
  let J := Score.J d q
  let u := smoothed Q J δ
  let v := averageLaw Q (deriv (kernel δ)) J
  have hc := kernel_smooth δ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hk := kernel_compact hδ
  have hi := clip_occupation hQ.1 hs.2 (flux_integrable H q hQ)
  have hu : Integrable u (plane s) := signed_L1 hQ.1 (Score.measurable q) hi hδ
  have hv : Integrable v (plane s) := (average_integral hQ.1 hd.continuous.measurable
    (hd.continuous.integrable_of_hasCompactSupport hk.deriv) (Score.measurable q) hi).1
  have ha := right_bdd hu hf.test
  have hb := right_bdd hv hf.test
  have he := right_bdd hu hf.space
  have hh := ae_mono (clip_time hs.2) ((sections H q hQ).and hf.dx)
  have hx : (fun z => rate H Q δ z*f z) =ᵐ[plane s] fun z => v z*f z/2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with ⟨t,x⟩ ht
    rw [Section.rate_eq H ht.1 hδ x,div_mul_eq_mul_div]
  rw [integral_congr_ae hx,integral_div]
  congr 1
  erw [plane,integral_prod _ hb,integral_prod _ he,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hh,ha.prod_right_ae,hb.prod_right_ae,he.prod_right_ae] with t ht h₁ h₂ h₃
  have hl := smooth_line (f := J) (Q := Q) hc hk ht.1.flux
  have hz := Score.integral_zero (hl.mul ht.2) h₁ (h₂.fun_add h₃)
  erw [integral_add h₂ h₃] at hz
  exact eq_neg_of_add_eq_zero_left hz

include H hQ in
theorem Probe.integral (hf : Probe d.T f g b) (hs : s ∈ Icc 0 d.T) :
    (∫ x, f (s,x) ∂(Q s : Measure ℝ)) - (∫ x, f (0,x) ∂(Q 0 : Measure ℝ)) =
      -(∫ z, Score.J d q z*b z ∂occupation s Q hQ.1)/2 +
       ∫ z, g z ∂occupation s Q hQ.1 := by
  have hl (t) (ht : t ∈ Icc 0 d.T) := endpoint (hf.cont t ht) (hf.support t ht) Q t
  have hv := (hl s hs).sub (hl 0 ⟨le_rfl,d.T_pos.le⟩)
  have hj := signed_test (short q hs.2) hQ.1 (Score.measurable q)
    (clip_occupation hQ.1 hs.2 (flux_integrable H q hQ)) hf.space
  have hu := signed_test (short q hs.2) hQ.1 (f := fun _ => 1) measurable_const
    (integrable_const _) hf.time
  simp only [one_mul] at hu
  apply tendsto_nhds_unique hv
  refine ((hj.neg.div_const 2).add hu).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [hf.balance H hQ hs (mesh_pos n),hf.flux H q hQ hs (mesh_pos n)]
  rfl

end Fisher

end
end LSV.Calibration.CIR
