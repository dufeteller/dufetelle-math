/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScoreRate
import LSV.Calibration.V5.Scalar
import LSV.ScalarScoreAllMoments

/-!
# From a single dyadic score estimate to the scalar source in (47)
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {Q : ℝ → ProbabilityMeasure ℝ}

def Bounds.order (B : Bounds P D) := 2 * conjExponent B.h

theorem Bounds.order_gt (B : Bounds P D) : 2 < B.order := by
  unfold order
  linarith [(Real.HolderConjugate.conjExponent B.one_lt).symm.lt]

theorem Bounds.source_bound (B : Bounds P D) {t : ℝ} (ht : t ∈ Icc 0 d.T) (s : ℝ) :
    B.source t s ≤ (2:ℝ)^(conjExponent B.h) * (d.T^B.order + t^B.order * |s|^B.order) := by
  have hp := (Real.HolderConjugate.conjExponent B.one_lt).symm.lt
  have hq := zero_le_one.trans hp.le
  have hu := one_add_rpow_le (s^2) _ (sq_nonneg _) hq
  rw [← sq_abs s,← rpow_two,← rpow_mul (abs_nonneg _),rpow_two,sq_abs] at hu
  refine (div_le_self (by positivity) hp.le).trans ?_
  rw [Real.mul_rpow (sq_nonneg _) (by positivity),← rpow_two,← rpow_mul ht.1]
  refine (mul_le_mul_of_nonneg_left hu (rpow_nonneg ht.1 _)).trans ?_
  rw [mul_left_comm,mul_add,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Real.rpow_le_rpow ht.1 ht.2
    (by unfold order; positivity : 0 ≤ B.order)) _) (by positivity)

theorem score_data_of_bands (B : Bounds P D) (q : Interval.PriceDensity d.T Q)
    (hc : Continuous Q) {S : ℝ × ℝ → ℝ} (hm : Measurable S)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), SectionDerivative univ
      (fun x => q.q (t,x)) (fun x => q.q (t,x) * S (t,x)))
    (hi : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      Integrable (fun x => |S (t,x)|^B.order) (Q t : Measure ℝ))
    {C : ℝ} (hC : 0 ≤ C) (h : ScoreBands d.T B.order C
      (fun t => ∫ x, |S (t,x)|^B.order ∂(Q t : Measure ℝ))) :
    Nonempty (ScoreData B Q) := by
  let f (z : ℝ × ℝ) := B.source z.1 (S z)
  have mf : Measurable f := by unfold f Bounds.source; fun_prop
  let K := (2:ℝ)^(conjExponent B.h)
  have h₁ : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      Integrable (fun x => f (t,x)) (Q t : Measure ℝ) ∧
      (∫ x, f (t,x) ∂(Q t : Measure ℝ)) ≤ K * (d.T^B.order +
        t^B.order * (∫ x, |S (t,x)|^B.order ∂(Q t : Measure ℝ))) := by
    filter_upwards [hi,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hG := ((integrable_const (d.T^B.order)).fun_add (ht.const_mul (t^B.order))).const_mul K
    have hu : Integrable (fun x => f (t,x)) (Q t : Measure ℝ) := by
      refine hG.mono' (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards with x
      change ‖B.source t (S (t,x))‖ ≤ _
      rw [Real.norm_of_nonneg (B.source_nonneg _ _)]
      exact B.source_bound ht' _
    have he := integral_mono hu hG (fun x => B.source_bound ht' (S (t,x)))
    rw [integral_const_mul,integral_add (integrable_const _) (ht.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at he
    exact ⟨hu,he⟩
  refine ⟨⟨q,S,hm,hd,h₁.mono fun _ hx => hx.1,?_⟩⟩
  have hj : 0 ≤ B.order := by linarith [B.order_gt]
  have hk := (h.summation d.T_pos hj hC).1
  unfold IntegrableOn at hk
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk
  refine (((integrable_const (d.T^B.order)).fun_add hk).const_mul K).mono'
    (scalar_narrow_pairing_measurable Q hc f mf).aestronglyMeasurable ?_
  filter_upwards [h₁] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => B.source_nonneg _ _))]
  exact ht.2

end
end LSV.Calibration.V5
