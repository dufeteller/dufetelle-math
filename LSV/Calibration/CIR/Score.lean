/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarProposition
import LSV.Calibration.V5.PriceParts

/-!
# Logarithmic price flux with a Borel representative and the bound in (3.5)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (H : V5.Target d)
  (q : PriceDensity d.T Q) {p : ℝ}

def J (d : V5.Data) {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity d.T Q) (w : ℝ × ℝ) :=
  d.ax w + d.a w + d.a w*q.score w

theorem measurable : Measurable (J d q) :=
  (d.measurable_ax.add d.ma).add (d.ma.mul q.score_measurable)

def constant := |H.K|+|H.amax|+1

theorem growth {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    ∀ᵐ x ∂(Q t : Measure ℝ), |J d q (t,x)| ≤ constant H * (1+|q.score (t,x)|) := by
  have ha : (Q t : Measure ℝ) ≪ volume := by
    rw [← q.law t ht]
    exact withDensity_absolutelyContinuous _ _
  have ht' := Ioc_subset_Icc_self ht
  filter_upwards [ha.ae_le (H.sections ht').2] with x hx
  have hb : |d.a (t,x)| ≤ |H.amax| := by
    rw [abs_of_pos (H.amin_pos.trans_le (H.bounds _ ht' x).1)]
    exact (H.bounds _ ht' x).2.trans (le_abs_self _)
  have he := abs_add_le (d.ax (t,x)) (d.a (t,x))
  unfold J constant
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [hx,hb,he,le_abs_self H.K,mul_le_mul_of_nonneg_right hb
    (abs_nonneg (q.score (t,x))),mul_nonneg (abs_nonneg H.K) (abs_nonneg (q.score (t,x))),
    abs_nonneg (q.score (t,x))]

include H in
theorem derivative (hQ : V5.PriceEquation d.a d.T Q) :
    ∀ᵐ t ∂volume.restrict (Icc 0 d.T), SectionDerivative univ
      (fun x => d.a (t,x)*q.q (t,x))
      (fun x => q.q (t,x)*J d q (t,x)-d.a (t,x)*q.q (t,x)) := by
  filter_upwards [(H.scalar_regular hQ q).w11,ae_restrict_mem measurableSet_Icc] with t hs ht
  have he : (fun x => q.q (t,x)*J d q (t,x)-d.a (t,x)*q.q (t,x)) =
      fun x => d.ax (t,x)*q.q (t,x)+d.a (t,x)*(q.q (t,x)*q.score (t,x)) := by
    funext x
    unfold J
    ring
  rw [he]
  exact (H.sections ht).1.mul hs.2.2

theorem scaled_bound (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    ∀ᵐ x ∂(Q t : Measure ℝ), |t * J d q (t,x)|^p ≤
      (constant H)^p * 2^p * (d.T^p + t^p*|q.score (t,x)|^p) := by
  have h₀ : 0 ≤ p := by linarith
  have hc : 0 ≤ constant H := by unfold constant; positivity
  filter_upwards [growth H q ht] with x hx
  rw [abs_mul,abs_of_pos ht.1,mul_rpow ht.1.le (abs_nonneg _)]
  have he := (rpow_le_rpow (abs_nonneg _) hx h₀)
  rw [mul_rpow hc (by positivity)] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left
    (one_add_rpow_le _ _ (abs_nonneg _) h₀) (rpow_nonneg hc _))
  apply (mul_le_mul_of_nonneg_left hh (rpow_nonneg ht.1.le p)).trans
  rw [← mul_assoc ((constant H)^p),mul_left_comm,mul_add,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (rpow_le_rpow ht.1.le ht.2 h₀) le_rfl) (by positivity)

include H in
theorem moments (hQ : V5.PriceEquation d.a d.T Q) (hp : 1 ≤ p) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      Integrable (fun x => |t*J d q (t,x)|^p) (Q t : Measure ℝ)) ∧
    IntegrableOn (fun t => ∫ x, |t*J d q (t,x)|^p ∂(Q t : Measure ℝ)) (Ioc 0 d.T) ∧
    IntegrableOn (fun t => t^p * V5.scorePower q p t) (Ioc 0 d.T) := by
  obtain ⟨K,hK,h⟩ := H.elliptic.scores d.T_pos hp
  obtain ⟨h₁,h₂⟩ := h hQ q
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at h₂
  have hk := (h₁.summation d.T_pos (zero_le_one.trans hp) hK.le).1
  let f (z : ℝ × ℝ) := |z.1*J d q z|^p
  let C := (constant H)^p*2^p
  have mf : Measurable f := (continuous_abs.measurable.comp
    (measurable_fst.mul (measurable q))).pow_const _
  have hs : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      Integrable (fun x => f (t,x)) (Q t : Measure ℝ) ∧
      (∫ x, f (t,x) ∂(Q t : Measure ℝ)) ≤ C * (d.T^p + t^p * V5.scorePower q p t) := by
    filter_upwards [h₂,ae_restrict_mem measurableSet_Ioc] with t hs ht
    have hu := ((integrable_const (d.T^p)).fun_add (hs.2.const_mul (t^p))).const_mul C
    have hb := scaled_bound H q hp ht
    have hi : Integrable (fun x => f (t,x)) (Q t : Measure ℝ) := by
      refine hu.mono' (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [hb] with x hx
      exact (Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)).trans_le hx
    refine ⟨hi,(integral_mono_ae hi hu hb).trans_eq ?_⟩
    rw [integral_const_mul,integral_add (integrable_const _) (hs.2.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    rfl
  refine ⟨hs.mono fun _ hx => hx.1,?_,hk⟩
  refine (((integrable_const (d.T^p)).fun_add hk).const_mul C).mono'
    (scalar_narrow_pairing_measurable Q hQ.1 f mf).aestronglyMeasurable ?_
  filter_upwards [hs] with t ht
  exact (Real.norm_of_nonneg (integral_nonneg (fun _ =>
    rpow_nonneg (abs_nonneg _) _))).trans_le ht.2

end Score
end
end LSV.Calibration.CIR
