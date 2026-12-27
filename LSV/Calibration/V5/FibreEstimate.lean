/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Production

/-!
# Integrated conditional dissipation

First integrate over the factor. The integrability of the signed production
is a consequence of the two-sided estimate and the unweighted squares.
-/

open MeasureTheory Set Real
open LSV.Interval (Point)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d}


def Directions.loss (D : Directions d) (t x M ax S : ℝ) (u g : ℝ → ℝ) (y : ℝ) :=
  D.production M ax S (u y) (d.eta (t,x,y) * g y) (t,x,y)

def Data.square (d : Data) (t x : ℝ) (u g : ℝ → ℝ) (y : ℝ) :=
  (u y)^2 + (d.eta (t,x,y) * g y)^2

def Data.dissipation (d : Data) (t x : ℝ) (u g : ℝ → ℝ) (y : ℝ) :=
  d.gap (t,x,y) * d.square t x u g y

theorem Directions.measurable_loss (D : Directions d) (t x M ax S : ℝ) {u g : ℝ → ℝ}
    (hu : Measurable u) (hg : Measurable g) :
    Measurable (D.loss t x M ax S u g) := by
  have := d.measurable_normalized
  have := d.ma
  have := d.mrho
  have := d.meta'
  have := d.mb
  have := D.maY
  have := D.mkY
  have := D.ml
  unfold loss production drift mixed
  fun_prop

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {t x : ℝ}

omit [IsProbabilityMeasure ν] in
theorem Data.dissipation_integrable (d : Data) (ht : t ∈ Icc 0 d.T)
    (hs : ∀ᵐ y ∂ν, y ∈ d.I) {u g : ℝ → ℝ} (hi : Integrable (d.square t x u g) ν) :
    Integrable (d.dissipation t x u g) ν := by
  have hm : Measurable (fun y => d.gap (t,x,y)) := by
    have := d.mrho
    unfold gap
    fun_prop
  refine hi.mono' (hm.aestronglyMeasurable.mul hi.1) ?_
  filter_upwards [hs] with y hy
  have he := d.gap_bounds (w := (t,x,y)) ⟨ht,hy⟩
  have hp : 0 ≤ d.square t x u g y := by unfold square; positivity
  rw [dissipation,Real.norm_of_nonneg (mul_nonneg he.1.le hp)]
  exact mul_le_of_le_one_left hp he.2

private theorem unit_average {R F : ℝ → ℝ} {a b C : ℝ} (hi : Integrable F ν)
    (hr : Integrable R ν) (hR : ∀ᵐ y ∂ν, 1 ≤ R y)
    (h : (∫ y, F y ∂ν) ≤ C * ∫ y, R y ∂ν) (ha : 0 < a) :
    (∫ y, a * (1+F y) + b ∂ν) ≤ a * (1+C) * (∫ y, R y ∂ν) + b := by
  have he := integral_mono_ae (integrable_const (1:ℝ)) hr hR
  rw [integral_add (((integrable_const (1:ℝ)).fun_add hi).const_mul a) (integrable_const _),
    integral_const_mul,integral_add (integrable_const _) hi]
  simp only [integral_const,probReal_univ,one_smul] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left (add_le_add he h) ha.le]

theorem Bounds.integrate_production (B : Bounds P D) (A : Target d)
    {C M ax : ℝ} (ht : t ∈ Ioc 0 d.T) (hs : ∀ᵐ y ∂ν, y ∈ d.I)
    (hr : Integrable (fun y => P.R (t,y)) ν)
    (hm : 0 < M) (hi : Integrable (fun y => B.cost B.h M (t,x,y)) ν)
    (hc : (∫ y, B.cost B.h M (t,x,y) ∂ν) ≤ C * (∫ y, P.R (t,y) ∂ν))
    (hx : |ax| ≤ A.K) (S : ℝ) {u g : ℝ → ℝ} (hu : Measurable u) (hg : Measurable g)
    (hgi : Integrable g ν) (h₂ : Integrable (d.square t x u g) ν) :
    Integrable (D.loss t x M ax S u g) ν ∧ Integrable (d.dissipation t x u g) ν ∧
    2*t*(∫ y, |g y| ∂ν) + t^2*(∫ y, D.loss t x M ax S u g y ∂ν) +
      t^2/8*(∫ y, d.dissipation t x u g y ∂ν) ≤
        A.factorCost * (1+C) * (∫ y, P.R (t,y) ∂ν) + A.priceCost * B.source t S := by
  have ht' : t ∈ Icc 0 d.T := Ioc_subset_Icc_self ht
  have hD := d.dissipation_integrable ht' hs h₂
  have hF := (((integrable_const (1:ℝ)).fun_add hi).const_mul A.factorCost).fun_add
    (integrable_const (A.priceCost * B.source t S))
  have hl : Integrable (fun y => t^2 * D.loss t x M ax S u g y) ν := by
    refine (hF.fun_add (h₂.const_mul (2*t^2))).mono'
      (measurable_const.mul (D.measurable_loss _ _ _ _ _ hu hg)).aestronglyMeasurable ?_
    filter_upwards [hs] with y hy
    exact B.abs_production A ht' hy hm hx S (u y) (d.eta (t,x,y) * g y)
  have he : Integrable (D.loss t x M ax S u g) ν := by
    convert hl.const_mul (t^2)⁻¹ using 1
    funext y
    exact (inv_mul_cancel_left₀ (pow_ne_zero 2 ht.1.ne') _).symm
  refine ⟨he,hD,?_⟩
  have h := integral_mono_ae (((hgi.abs.const_mul (2*t)).fun_add hl).fun_add
    (hD.const_mul (t^2/8))) hF (hs.mono fun y hy =>
      B.entropy_production A ht' hy hm hx S (u y) (g y))
  rw [integral_add ((hgi.abs.const_mul _).fun_add hl) (hD.const_mul _),
    integral_add (hgi.abs.const_mul _) hl,integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  exact h.trans (unit_average hi hr (hs.mono fun y hy =>
    P.R_one (w := (t,x,y)) ⟨ht',hy⟩) hc A.factorCost_pos)

/-- Conditional form of (46) after absorption of the vertical entropy term.
The set of good time-price pairs is uniform over the laws and scores. -/
theorem Bounds.fibre_estimate (B : Bounds P D) (A : Target d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν ≪ volume.restrict d.I →
      Integrable (fun y => P.R (t,y)) ν →
      ∀ ax S : ℝ, |ax| ≤ A.K → ∀ u g : ℝ → ℝ, Measurable u → Measurable g →
      Integrable g ν → Integrable (d.square t x u g) ν →
      let M := ∫ y, d.normalized (t,x,y) ∂ν
      Integrable (D.loss t x M ax S u g) ν ∧ Integrable (d.dissipation t x u g) ν ∧
      2*t*(∫ y, |g y| ∂ν) + t^2*(∫ y, D.loss t x M ax S u g y ∂ν) +
        t^2/8*(∫ y, d.dissipation t x u g y ∂ν) ≤
          K * (∫ y, P.R (t,y) ∂ν) + A.priceCost * B.source t S := by
  obtain ⟨C,hC,h⟩ := B.coefficient_control B.one_lt B.lt_max
  refine ⟨A.factorCost * (1+C),mul_pos A.factorCost_pos (by positivity),?_⟩
  have ht : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), t ∈ Ioc 0 d.T := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [h,ht] with t ht' ht
  filter_upwards [ht'] with x h
  intro ν hν ha hr ax S hx u g hu hg hgi h₂
  obtain ⟨hm,_,hi,hc⟩ := h ν hν ha hr
  exact B.integrate_production A ht (ha.ae_le (ae_restrict_mem d.isOpen.measurableSet))
    hr hm hi hc hx S hu hg hgi h₂

end
end LSV.Calibration.V5
