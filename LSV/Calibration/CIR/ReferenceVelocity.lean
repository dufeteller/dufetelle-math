/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootTestingLimit

/-!
# Convolving the scalar equation in space for the time score test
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


def rate (H : V5.Target d) (Q : ℝ → ProbabilityMeasure ℝ) (δ : ℝ) :=
  weighted Q H.elliptic.coeff (deriv (kernel δ))

theorem test_support (hk : HasCompactSupport k) (x : ℝ) :
    HasCompactSupport (fun y => k (x-y)) := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun t => x-t
      invFun := fun t => x-t
      left_inv := fun _ => sub_sub_cancel _ _
      right_inv := fun _ => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  exact hk.comp_homeomorph e

include hQ in
theorem rate_bdd (hδ : 0 < δ) : Bdd (rate H Q δ) :=
  weighted_bdd hQ.1 (contDiff_infty_iff_deriv.mp (kernel_smooth δ)).2
    (kernel_compact hδ).deriv H.elliptic.coeff_bdd

include hQ in
theorem primitive (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (x : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    averageLaw Q k (fun _ => 1) (t,x) = averageLaw Q k (fun _ => 1) (0,x) +
      ∫ v in 0..t, weighted Q H.elliptic.coeff (deriv k) (v,x) := by
  simp only [averageLaw,scalarMeasureConvolution,mul_one]
  rw [hQ.2 (fun y => k (x-y)) (hc.comp (contDiff_const.sub contDiff_id)) (test_support hk x) t ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun v hv => (weighted_eq H.elliptic hc hk Q ⟨hv.1,hv.2.trans ht.2⟩ x).symm

theorem timed_primitive (ht : 0 < T) {P V : Field}
    (hi : ∀ x : ℝ, Integrable (fun s => V (s,x)) (times T))
    (he : ∀ x : ℝ, ∀ t ∈ Icc 0 T, P (t,x) = P (0,x) + ∫ r in 0..t, V (r,x)) :
    Timed T P V := by
  intro x
  have ha := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hi x)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => P (0,x)) 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  constructor
  · apply (hc.add (ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    rw [uIcc_of_le ht.le]
    exact fun s h => (he x s h).symm
  rw [times,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha.ae_hasDerivAt_integral]
    with t hst h
  have hu : t ∈ uIcc 0 T := by rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hst
  refine ((h hu _ left_mem_uIcc).const_add (P (0,x))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hst.1 hst.2] with z hz
  exact he x _ hz

include hQ in
theorem timed (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) :
    Timed d.T (averageLaw Q k (fun _ => 1)) (weighted Q H.elliptic.coeff (deriv k)) := by
  have hb := weighted_bdd hQ.1 (contDiff_infty_iff_deriv.mp hc).2 hk.deriv H.elliptic.coeff_bdd
  exact timed_primitive d.T_pos (fun _ => hb.integrable (measurable_id.prodMk measurable_const))
    (fun x _ => primitive H hQ hc hk x)

end Fisher

end
end LSV.Calibration.CIR
