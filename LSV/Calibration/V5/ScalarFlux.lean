/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarMollifier

/-!
# An exact divergence equation for the smoothed price density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


namespace Elliptic

def coeff (H : Elliptic a T) : Field := fun z => if z.1 ∈ Icc 0 T then a z else H.lo

variable (H : Elliptic a T)

theorem coeff_eq {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : H.coeff (t,x) = a (t,x) :=
  ite_eq_left ht

theorem coeff_bdd : Bdd H.coeff := by
  refine ⟨Measurable.ite (measurableSet_Icc.preimage measurable_fst) H.measurable measurable_const,
    H.lo+|H.hi|,add_nonneg H.positive.le (abs_nonneg _),?_⟩
  rintro ⟨t,x⟩
  have hp := H.positive
  by_cases ht : t ∈ Icc 0 T
  · rw [H.coeff_eq ht,abs_of_pos (hp.trans_le (H.bounds t ht x).1)]
    linarith [(H.bounds t ht x).2,le_abs_self H.hi]
  simp only [coeff,ite_eq_right ht,abs_of_pos hp]
  exact le_add_of_nonneg_right (abs_nonneg _)

end Elliptic

def weighted (Q : ℝ → ProbabilityMeasure ℝ) (a : Field) (k : ℝ → ℝ) : Field :=
  fun z => (averageLaw Q (deriv k) a z + averageLaw Q k a z)/2

theorem weighted_bdd (hQ : Continuous Q) {k : ℝ → ℝ} (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (ha : Bdd a) : Bdd (weighted Q a k) := by
  have h := average_bdd hQ hc.continuous hk ha
  have h' := average_bdd hQ (contDiff_infty_iff_deriv.mp hc).2.continuous hk.deriv ha
  obtain ⟨M,hM,hm⟩ := h.bound
  obtain ⟨N,hN,hn⟩ := h'.bound
  refine ⟨(h'.meas.add h.meas).div_const _,(N+M)/2,by positivity,fun z => ?_⟩
  unfold weighted
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hn _) (hm _))) (by norm_num)

theorem weighted_dx (Q : ℝ → ProbabilityMeasure ℝ) {k : ℝ → ℝ} (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (ha : Bdd a) (t x : ℝ) :
    HasDerivAt (fun y => weighted Q a k (t,y)) (weighted Q a (deriv k) (t,x)) x :=
  ((average_dx Q (contDiff_infty_iff_deriv.mp hc).2 hk.deriv ha t x).add
    (average_dx Q hc hk ha t x)).div_const _

theorem weighted_eq (H : Elliptic a T) {k : ℝ → ℝ} (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (Q : ℝ → ProbabilityMeasure ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    weighted Q H.coeff (deriv k) (t,x) =
      ∫ y, a (t,y)/2 * (deriv (deriv (fun y => k (x-y))) y -
        deriv (fun y => k (x-y)) y) ∂(Q t : Measure ℝ) := by
  have hi {l : ℝ → ℝ} (hl : Continuous l) (hk' : HasCompactSupport l) :
      Integrable (fun y => l (x-y) * H.coeff (t,y)) (Q t : Measure ℝ) := by
    obtain ⟨M,_,hm⟩ := H.coeff_bdd.bound
    exact scalarMeasureConvolution_slice_integrable (Q t) l (fun y => H.coeff (t,y)) hl hk'
      (H.coeff_bdd.meas.comp (measurable_const.prodMk measurable_id)) M (fun _ => hm _) x
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have he {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) :
      deriv (fun y => l (x-y)) = fun y => -deriv l (x-y) := by
    funext y
    simpa only [Function.comp_def,mul_neg,mul_one] using
      (((hl.differentiable (by simp) (x-y)).hasDerivAt).comp y
        ((hasDerivAt_id' y).const_sub x)).deriv
  unfold weighted averageLaw scalarMeasureConvolution
  rw [← integral_add (hi hdd.continuous hk.deriv.deriv) (hi hd.continuous hk.deriv),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [H.coeff_eq ht,he hc,deriv.fun_neg,he hd]
  ring

theorem PriceEquation.smoothed (hQ : PriceEquation a T Q) (H : Elliptic a T)
    (hδ : 0 < δ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    V5.density Q δ (t,x) - V5.density Q δ (s,x) =
      ∫ v in s..t, weighted Q H.coeff (deriv (scalarScaledBump δ)) (v,x) := by
  let k := scalarScaledBump δ
  have hc := scalarScaledBump_smooth δ
  have hk := bump_compact hδ
  have hr : HasCompactSupport (fun y => k (x-y)) := by
    let e : ℝ ≃ₜ ℝ :=
      { toFun := fun t => x-t
        invFun := fun t => x-t
        left_inv := fun _ => sub_sub_cancel _ _
        right_inv := fun _ => sub_sub_cancel _ _
        continuous_toFun := continuous_const.sub continuous_id
        continuous_invFun := continuous_const.sub continuous_id }
    exact hk.comp_homeomorph e
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hb := weighted_bdd hQ.1 hd hk.deriv H.coeff_bdd
  have he (u : ℝ) (hu : u ∈ Icc 0 T) :
      V5.density Q δ (u,x) = V5.density Q δ (0,x) +
        ∫ v in 0..u, weighted Q H.coeff (deriv k) (v,x) := by
    simp only [V5.density,averageLaw,scalarMeasureConvolution,mul_one]
    rw [hQ.2 (fun y => scalarScaledBump δ (x-y)) (hc.comp (contDiff_const.sub contDiff_id)) hr u hu]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun v hv => (weighted_eq H hc hk Q ⟨hv.1,hv.2.trans hu.2⟩ x).symm
  rw [he t ht,he s hs,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hb.vertical x 0 s) (hb.vertical x s t),
    add_sub_cancel_left]

end
end LSV.Calibration.V5
