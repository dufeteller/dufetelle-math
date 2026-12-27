/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Hypotheses

/-!
# Uniform estimates for the geometric normalization

Two points bracketing the average of log V suffice. They can depend on
time and price, since the ratio bound holds for every pair of factor values.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d}

theorem Potential.segment_bound (P : Potential d) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ Icc d.left d.right, P.R (t,y) ≤ K := by
  obtain ⟨A,hA,h⟩ := P.envelope
  have hc := (P.continuous P.U (by simp)).mono
    (Set.prod_mono (Subset.refl (Icc 0 d.T)) d.segment)
  obtain ⟨z,_,hz⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr d.T_pos.le).prod (nonempty_Icc.mpr d.lt.le)) hc
  refine ⟨A * exp (P.alpha * P.U z), by positivity, fun t ht y hy => ?_⟩
  have hU : P.U (t,y) ≤ P.U z := hz ⟨ht,hy⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU P.alpha_pos.le)) hA.le)
  linarith [h t ht y (d.segment hy), P.lower t ht y (d.segment hy),
    abs_nonneg (P.Ut (t,y)), abs_nonneg (P.Uy (t,y)), abs_nonneg (P.Uyy (t,y))]

/-- Comparison with *every* value on the reference segment, in both directions. -/
theorem Bounds.segment_powers (B : Bounds P D) {β : ℝ} (hb : 1 < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I, ∀ z ∈ Icc d.left d.right,
      (d.V (t,x,y) / d.V (t,x,z))^β ≤ C * P.R (t,y) ∧
      (d.V (t,x,z) / d.V (t,x,y))^β ≤ C * P.R (t,y) := by
  obtain ⟨A,hA,h⟩ := B.powers β hb htop
  obtain ⟨K,hK,hk⟩ := P.segment_bound
  refine ⟨A * (1+K), by positivity, fun t ht x y hy z hz => ?_⟩
  have aux (u v : ℝ) (hu : u ∈ d.I) (hv : v ∈ d.I) :
      (d.V (t,x,u) / d.V (t,x,v))^β ≤ A * (P.R (t,u)+P.R (t,v)) := by
    have hg := d.gap_bounds (w := (t,x,v)) ⟨ht,hv⟩
    have hu' := d.gap_bounds (w := (t,x,u)) ⟨ht,hu⟩
    have hp := div_pos (d.V_pos _ ht x _ hu) (d.V_pos _ ht x _ hv)
    have hr := Real.rpow_le_rpow hp.le (le_div_self hp.le hg.1 hg.2)
      (zero_lt_one.trans hb).le
    exact hr.trans ((le_add_of_nonneg_left (Real.rpow_nonneg
      (mul_nonneg hu'.1.le (sq_nonneg _)) (-β))).trans (h (t,x,u) ⟨ht,hu⟩ v hv))
  have hr := (P.lower t ht y hy).trans (P.upper t ht y hy)
  have he : A * (P.R (t,y)+P.R (t,z)) ≤ A * (1+K) * P.R (t,y) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hk t ht z hz]) hA.le
  exact ⟨(aux y z hy (d.segment hz)).trans he,
    (aux z y (d.segment hz) hy).trans (by rwa [add_comm])⟩

theorem Bounds.log_integrable (B : Bounds P D) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    IntegrableOn (fun y => log (d.V (t,x,y))) (Icc d.left d.right) := by
  obtain ⟨C,_,h⟩ := B.segment_powers B.one_lt B.lt_max
  let a := d.V (t,x,d.left)
  have hl := d.segment (left_mem_Icc.mpr d.lt.le)
  have ha : 0 < a := d.V_pos t ht x _ hl
  have hm : Measurable (fun y => log (d.V (t,x,y))) := (d.mV.comp (measurable_const.prodMk
    (measurable_const.prodMk (measurable_id : Measurable (@id ℝ))))).log
  refine (integrable_const (μ := volume.restrict (Icc d.left d.right))
    (|log a| + (1 + C * P.R (t,d.left)))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  obtain ⟨hu,hv⟩ := h t ht x _ hl y hy
  have hp := d.V_pos t ht x y (d.segment hy)
  have aux {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : (u/v)^B.h ≤ C * P.R (t,d.left)) :
      log u - log v ≤ 1 + C * P.R (t,d.left) := by
    rw [← log_div hu.ne' hv.ne']
    have hq := div_pos hu hv
    have h₀ := (Real.rpow_nonneg hq.le B.h).trans he
    rcases le_total (u/v) 1 with h'|h'
    · linarith [Real.log_le_sub_one_of_pos hq]
    linarith [(Real.self_le_rpow_of_one_le h' B.one_lt.le).trans he,
      Real.log_le_sub_one_of_pos hq]
  change ‖log (d.V (t,x,y))‖ ≤ _
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [aux ha hp hu, neg_le_abs (log a)],
    by linarith [aux hp ha hv, le_abs_self (log a)]⟩

/-- Equation (11) with a single constant independent of time and price. -/
theorem Bounds.normalized_powers (B : Bounds P D) {β : ℝ} (hb : 1 < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I,
      d.normalized (t,x,y)^β + ((d.normalized (t,x,y))⁻¹)^β ≤ C * P.R (t,y) := by
  obtain ⟨C,hC,h⟩ := B.segment_powers hb htop
  refine ⟨2*C,by positivity,fun t ht x y hy => ?_⟩
  have hv : volume (Icc d.left d.right) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr d.lt)).ne'
  have hf : volume (Icc d.left d.right) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  obtain ⟨u,hu,h₁⟩ := exists_le_setAverage hv hf (B.log_integrable ht x)
  obtain ⟨v,hv,h₂⟩ := exists_setAverage_le hv hf (B.log_integrable ht x)
  have h₃ : d.V (t,x,u) ≤ d.scale.c (t,x) :=
    (exp_log (d.V_pos _ ht x _ (d.segment hu))).symm.le.trans (exp_le_exp.mpr h₁)
  have h₄ : d.scale.c (t,x) ≤ d.V (t,x,v) :=
    (exp_le_exp.mpr h₂).trans_eq (exp_log (d.V_pos _ ht x _ (d.segment hv)))
  have hp := d.V_pos _ ht x y hy
  have hq := d.scale.positive (t,x)
  have hb' := (zero_lt_one.trans hb).le
  have hpos := div_pos hp hq
  change (d.V (t,x,y)/d.scale.c (t,x))^β + ((d.V (t,x,y)/d.scale.c (t,x))⁻¹)^β ≤ _
  rw [inv_div, two_mul, add_mul]
  exact add_le_add
    ((rpow_le_rpow hpos.le (div_le_div_of_nonneg_left hp.le
      (d.V_pos _ ht x u (d.segment hu)) h₃) hb').trans (h t ht x y hy u hu).1)
    ((rpow_le_rpow (div_pos hq hp).le (div_le_div_of_nonneg_right h₄ hp.le) hb').trans
      (h t ht x y hy v hv).2)

end
end LSV.Calibration.V5
