/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Normalization
import Foundations.MeasureTheory.PositiveMoments

/-!
# Weighted coefficient control on conditional probabilities (Lemma 2)

The reversed draw in the price diffusion estimate is essential. After
integration in just one variable the bound is a multiple of R(y) + E R.
This also gives integrability on the fibre before any second integration.
-/

open MeasureTheory Set Real
open LSV.Interval (Point)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {μ : Measure ℝ}
  [IsProbabilityMeasure μ]

def Bounds.cost (B : Bounds P D) (β M : ℝ) (w : Point) :=
  let v := d.normalized w
  let r := v / M
  (d.gap w * r)^(-β) + (d.gap w * d.eta w^2)^(-β) + v^β + (v⁻¹)^β +
    (D.drift w^2 + D.mixed w^2 + r * D.l w^2) / d.gap w + (|d.b w| + d.eta w^2)^B.h

theorem Bounds.measurable_cost (B : Bounds P D) (β M : ℝ) : Measurable (B.cost β M) := by
  have h₁ := d.measurable_normalized
  have h₂ := d.mrho
  have h₃ := d.meta'
  have h₄ := d.mb
  have h₅ := D.maY
  have h₆ := D.mkY
  have h₇ := D.ml
  unfold cost Data.gap Directions.drift Directions.mixed
  fun_prop

/-- Average a two-draw bound over the second draw. -/
private theorem average_bound {f R : ℝ → ℝ} {a b C r : ℝ}
    (hi : Integrable f μ) (hr : Integrable R μ)
    (h : ∀ᵐ z ∂μ, a * f z + b ≤ C * (r + R z)) :
    a * (∫ z, f z ∂μ) + b ≤ C * (r + ∫ z, R z ∂μ) := by
  have e := integral_mono_ae ((hi.const_mul a).fun_add (integrable_const b))
    (((integrable_const r).fun_add hr).const_mul C) h
  rwa [integral_add (hi.const_mul a) (integrable_const b),integral_const_mul,
    integral_const_mul,integral_add (integrable_const r) hr,integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at e

/-- The factor on which the inverse variance is evaluated carries the gap. -/
private theorem inverse_gap {v R : ℝ → ℝ} {β g y C : ℝ} (hb : 1 < β)
    (hp : ∀ᵐ z ∂μ, 0 < v z) (hi : Integrable v μ)
    (hiβ : Integrable (fun z => v z ^ β) μ) (hr : Integrable R μ)
    (hy : 0 < v y) (hg : 0 < g)
    (h : ∀ᵐ z ∂μ, (v z / v y / g)^β ≤ C * (R z + R y)) :
    (g * (v y / (∫ z, v z ∂μ)))^(-β) ≤ C * (R y + ∫ z, R z ∂μ) := by
  let M := ∫ z, v z ∂μ
  have hm : 0 < M := LSV.probability_positive_mean v hi hp
  have ha := inv_pos.mpr (mul_pos hg hy)
  have he : ∀ᵐ z ∂μ, ((g*v y)⁻¹)^β * v z ^ β + 0 ≤ C * (R y + R z) := by
    filter_upwards [hp,h] with z hz hh
    rw [add_zero,← mul_rpow ha.le hz.le,show (g*v y)⁻¹ * v z = v z / v y / g by
      field_simp, add_comm (R y)]
    exact hh
  have hj := LSV.probability_mean_power_le _ _ hb.le (hp.mono fun _ hz => hz.le) hi hiβ
  have heq : g * (v y / M) = ( (g*v y)⁻¹ * M )⁻¹ := by simp [div_eq_mul_inv,mul_assoc,mul_comm]
  change (g * (v y / M))^(-β) ≤ _
  rw [heq,inv_rpow (mul_pos ha hm).le,Real.rpow_neg (mul_pos ha hm).le,inv_inv,
    mul_rpow ha.le hm.le]
  exact (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg ha.le _)).trans
    (by simpa only [add_zero] using average_bound hiβ hr he)

/-- Here the gap stays on the differentiated variable. The non-tilted
terms are retained inside the same estimate, with the original constant. -/
private theorem derivative_gap {v R : ℝ → ℝ} {g y C l b : ℝ}
    (hp : ∀ᵐ z ∂μ, 0 < v z) (hi : Integrable v μ)
    (hii : Integrable (fun z => (v z)⁻¹) μ) (hr : Integrable R μ)
    (hy : 0 < v y) (hg : 0 < g)
    (h : ∀ᵐ z ∂μ, v y / v z * l^2 / g + b ≤ C * (R y + R z)) :
    v y / (∫ z, v z ∂μ) * l^2 / g + b ≤ C * (R y + ∫ z, R z ∂μ) := by
  have eq (a : ℝ) : v y / a * l^2 / g = v y * l^2 / g * a⁻¹ := by
    rw [div_eq_mul_inv (v y)]; ring
  simp_rw [eq] at h ⊢
  exact (add_le_add_left (mul_le_mul_of_nonneg_left
    (LSV.probability_inverse_mean_le v hi hp hii) (by positivity : 0 ≤ v y * l^2 / g)) b).trans
      (average_bound hii hr h)

/-- Lemma 2 in conditional form. The constant precedes time and price.
The set of good time-price pairs works for every absolutely continuous
conditional law and every law-specific finite R moment. -/
theorem Bounds.coefficient_control (B : Bounds P D) {β : ℝ} (hb : 1 < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν ≪ volume.restrict d.I →
      Integrable (fun y => P.R (t,y)) ν →
      let v := fun y => d.normalized (t,x,y)
      let M := ∫ y, v y ∂ν
      let F := fun y => B.cost β M (t,x,y)
      0 < M ∧ (∫ y, v y / M ∂ν) = 1 ∧ Integrable F ν ∧
        (∫ y, F y ∂ν) ≤ C * (∫ y, P.R (t,y) ∂ν) := by
  obtain ⟨A,hA,hp⟩ := B.powers β hb htop
  obtain ⟨K,hK,hv⟩ := B.normalized_powers hb htop
  have hd : MeasurableSet d.domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
  have he := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) ((ae_restrict_iff' hd).mp B.entropy)
  let L := 3*A + K + B.C
  have hL : 0 < L := by unfold L; linarith [B.positive]
  refine ⟨2*L, by positivity, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [he] with t et
  intro ht
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) et] with x ex
  intro ν hν hν' hR v M F
  let R (y : ℝ) := P.R (t,y)
  let E := ∫ y, R y ∂ν
  have hs : ∀ᵐ y ∂ν, y ∈ d.I := hν'.ae_le (ae_restrict_mem d.isOpen.measurableSet)
  have hx := (hν'.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).ae_le ex
  have h₀ (y : ℝ) (hy : y ∈ d.I) : 0 < v y :=
    div_pos (d.V_pos _ ht _ _ hy) (d.scale.positive _)
  have h₁ := hs.mono h₀
  have hm : Measurable v := d.measurable_normalized.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hvi : Integrable (fun y => v y ^ β) ν := by
    refine (hR.const_mul K).mono' (hm.pow_const β).aestronglyMeasurable ?_
    filter_upwards [hs] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ y hy).le _)]
    exact (le_add_of_nonneg_right (Real.rpow_nonneg (inv_nonneg.mpr (h₀ y hy).le) β)).trans
      (hv t ht x y hy)
  have hvj : Integrable (fun y => ((v y)⁻¹) ^ β) ν := by
    refine (hR.const_mul K).mono' (hm.inv.pow_const β).aestronglyMeasurable ?_
    filter_upwards [hs] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (h₀ y hy).le) _)]
    exact (le_add_of_nonneg_left (Real.rpow_nonneg (h₀ y hy).le β)).trans (hv t ht x y hy)
  have hi := LSV.probability_integrable_of_power v β hb.le hm.aestronglyMeasurable
    (h₁.mono fun _ hy => hy.le) hvi
  have hii := LSV.probability_integrable_of_power (fun y => (v y)⁻¹) β hb.le
    hm.inv.aestronglyMeasurable (h₁.mono fun _ hy => (inv_pos.mpr hy).le) hvj
  have hM : 0 < M := LSV.probability_positive_mean v hi h₁
  have hE : 0 ≤ E := integral_nonneg_of_ae (hs.mono fun y hy =>
    zero_le_one.trans ((P.lower _ ht y hy).trans (P.upper _ ht y hy)))
  have dom : ∀ᵐ y ∂ν, ‖F y‖ ≤ L * (R y + E) := by
    filter_upwards [hs,hx] with y hy hy'
    let w : Point := (t,x,y)
    have hw : w ∈ d.domain := ⟨ht,hy⟩
    have hg := (d.gap_bounds hw).1
    have hη := d.eta_pos _ ht x y hy
    have hy₀ := h₀ y hy
    have ht₁ := inverse_gap (R := R) (C := A) hb h₁ hi hvi hR hy₀ hg (by
      filter_upwards [hs] with z hz
      have hz' : (t,x,z) ∈ d.domain := ⟨ht,hz⟩
      rw [show v z / v y = d.ratio (t,x,z) y from d.normalized_ratio _ _]
      exact (le_add_of_nonneg_left (Real.rpow_nonneg
        (mul_nonneg (d.gap_bounds hz').1.le (sq_nonneg _)) (-β))).trans
          (hp (t,x,z) hz' y hy))
    have ht₂ : (d.gap w * d.eta w^2)^(-β) ≤ A * (R y + R y) :=
      (le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg
        (div_pos (d.V_pos t ht x y hy) (d.V_pos t ht x y hy)).le hg.le) β)).trans (hp w hw y hy)
    let b := (D.drift w^2 + D.mixed w^2) / d.gap w + (|d.b w| + d.eta w^2)^B.h
    have ht₃ := derivative_gap (R := R) (C := B.C) (b := b) (l := D.l w)
      h₁ hi hii hR hy₀ hg (by
        filter_upwards [hs] with z hz
        rw [show v y / v z = d.ratio w z from d.normalized_ratio _ _]
        have hh := hy' hw z hz
        change (|d.b w| + d.eta w^2)^B.h +
          (D.drift w^2 + D.mixed w^2 + d.ratio w z * D.l w^2) / d.gap w ≤
            B.C * (R y + R z) at hh
        unfold b
        rw [add_div] at hh
        linarith only [hh])
    have ht₄ : v y ^ β + ((v y)⁻¹)^β ≤ K * R y := hv t ht x y hy
    change ‖(d.gap w * (v y / M))^(-β) + (d.gap w * d.eta w^2)^(-β) +
        v y^β + ((v y)⁻¹)^β +
        (D.drift w^2 + D.mixed w^2 + v y / M * D.l w^2) / d.gap w +
        (|d.b w| + d.eta w^2)^B.h‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity), add_div]
    unfold b at ht₃
    unfold L E M
    unfold E at hE
    linarith only [ht₁, ht₂, ht₃, ht₄, mul_nonneg hK.le hE, mul_nonneg hA.le hE]
  have hmf : Measurable F := (B.measurable_cost β M).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hj : Integrable (fun y => L * (R y + E)) ν :=
    (hR.fun_add (integrable_const E)).const_mul L
  have hF := hj.mono' hmf.aestronglyMeasurable dom
  refine ⟨hM, by rw [integral_div]; exact div_self hM.ne', hF, ?_⟩
  refine (integral_mono_ae hF hj (dom.mono fun _ h => (le_norm_self _).trans h)).trans_eq ?_
  rw [integral_const_mul, integral_add hR (integrable_const E), integral_const,
    probReal_univ, one_smul]
  unfold E R
  ring

end
end LSV.Calibration.V5
