/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model
import Mathlib.MeasureTheory.Integral.Prod
import Foundations.MeasureTheory.NormalizedRatioMoments

/-!
# Two conditional draws at the same time and price

All moment bounds below are consequences of the coefficient inequalities and
the single integral of R on the fibre. In particular there is no assumption
on the value or inverse of the normalizing constant.
-/

open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem integrable_from_anchor {f R : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hR : Integrable R μ) (ha : 0 < a)
    (hb : ∀ᵐ y ∂μ, 0 ≤ f y ∧ f y * a ≤ C * (R y + b)) : Integrable f μ := by
  apply (((hR.add (integrable_const b)).const_mul C).div_const a).mono'
    hf.aestronglyMeasurable
  filter_upwards [hb] with y hy
  rw [Real.norm_of_nonneg hy.1]
  exact (le_div_iff₀ ha).mpr hy.2

private theorem product_bound {f g R : ℝ → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hR : Integrable R μ)
    (h : ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, f y * g z ≤ C * (R y + R z)) :
    (∫ y, f y ∂μ) * (∫ z, g z ∂μ) ≤ 2 * C * (∫ y, R y ∂μ) := by
  have ha : ∀ᵐ y ∂μ, f y * (∫ z, g z ∂μ) ≤ C * (R y + ∫ z, R z ∂μ) := by
    filter_upwards [h] with y hy
    have hi : Integrable (fun z => C * (R y + R z)) μ :=
      ((integrable_const (R y)).add hR).const_mul C
    have hh := integral_mono_ae (hg.const_mul (f y)) hi hy
    rwa [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hR,
      integral_const, probReal_univ, one_smul] at hh
  have hi : Integrable (fun y => C * (R y + ∫ z, R z ∂μ)) μ :=
    (hR.add (integrable_const _)).const_mul C
  have hh := integral_mono_ae (hf.mul_const _) hi ha
  rw [integral_mul_const, integral_const_mul, integral_add hR (integrable_const _),
    integral_const, probReal_univ, one_smul] at hh
  exact hh.trans_eq (by ring)

variable {d : Model} {P : Potential d} {D : Directions d}

def Model.fibre (d : Model) (t x y : ℝ) : ℝ := d.V (t,x,y)

def Model.mean (d : Model) (t x : ℝ) (ν : Measure ℝ) : ℝ :=
  ∫ y, d.fibre t x y ∂ν

def Model.weight (d : Model) (t x : ℝ) (ν : Measure ℝ) (y : ℝ) : ℝ :=
  d.fibre t x y / d.mean t x ν

theorem Model.measurable_fibre (d : Model) (t x : ℝ) : Measurable (d.fibre t x) :=
  d.mV.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The order and its constant are chosen before the price, the time and
the probability on the fibre. Both signs use precisely the same order. -/
theorem Bounds.normalized_moments (B : Bounds P D) (β : ℝ)
    (hβ : 1 < β) (hb : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ ν : Measure ℝ,
      IsProbabilityMeasure ν → (∀ᵐ y ∂ν, y ∈ d.I) →
      Integrable (fun y => P.R (t,y)) ν →
      Integrable (d.fibre t x) ν ∧
      Integrable (fun y => (d.fibre t x y)⁻¹) ν ∧
      0 < d.mean t x ν ∧
      (∫ y, d.weight t x ν y ∂ν) = 1 ∧
      Integrable (fun y => (d.weight t x ν y)^β) ν ∧
      Integrable (fun y => ((d.weight t x ν y)⁻¹)^β) ν ∧
      (∫ y, (d.weight t x ν y)^β ∂ν) ≤ C * (∫ y, P.R (t,y) ∂ν) ∧
      (∫ y, ((d.weight t x ν y)⁻¹)^β ∂ν) ≤ C * (∫ y, P.R (t,y) ∂ν) := by
  obtain ⟨K,hK,hpair⟩ := B.powers β hβ hb
  refine ⟨2*K, by positivity, ?_⟩
  intro t ht x ν hν hs hR
  let v := d.fibre t x
  have hv : Measurable v := d.measurable_fibre t x
  have hpos : ∀ y ∈ d.I, 0 < v y := d.V_pos t ht x
  have ha := hpos d.anchor d.anchor_mem
  have hav : ∀ᵐ y ∂ν, 0 < v y := hs.mono fun y hy => hpos y hy
  have h (y : ℝ) (hy : y ∈ d.I) (z : ℝ) (hz : z ∈ d.I) :
      v y ^ β * ((v z)⁻¹)^β ≤ K * (P.R (t,y) + P.R (t,z)) := by
    rw [← Real.mul_rpow (hpos y hy).le (inv_nonneg.mpr (hpos z hz).le), ← div_eq_mul_inv]
    exact (le_add_of_nonneg_left (Real.rpow_nonneg (d.eta_pos t ht x y hy).le (-2*β))).trans
      (hpair t ht x y hy z hz)
  have hp : Integrable (fun y => v y ^ β) ν := by
    refine integrable_from_anchor (b := P.R (t,d.anchor)) (C := K)
      (hv.pow_const β) hR (Real.rpow_pos_of_pos (inv_pos.mpr ha) β) ?_
    exact hs.mono fun y hy => ⟨Real.rpow_nonneg (hpos y hy).le _,
      h y hy d.anchor d.anchor_mem⟩
  have hm : Integrable (fun y => ((v y)⁻¹)^β) ν := by
    refine integrable_from_anchor (b := P.R (t,d.anchor)) (C := K)
      (hv.inv.pow_const β) hR (Real.rpow_pos_of_pos ha β) ?_
    filter_upwards [hs] with y hy
    refine ⟨Real.rpow_nonneg (inv_nonneg.mpr (hpos y hy).le) _, ?_⟩
    rw [mul_comm, add_comm]
    exact h d.anchor d.anchor_mem y hy
  have hi := LSV.probability_integrable_of_power v β hβ.le hv.aestronglyMeasurable
    (hav.mono fun _ hy => hy.le) hp
  have hii := LSV.probability_integrable_of_power (fun y => (v y)⁻¹) β hβ.le
    hv.inv.aestronglyMeasurable (hav.mono fun _ hy => (inv_pos.mpr hy).le) hm
  have hM : 0 < d.mean t x ν := LSV.probability_positive_mean v hi hav
  have hone : (∫ y, d.weight t x ν y ∂ν) = 1 := by
    unfold Model.weight
    rw [integral_div]
    exact div_self hM.ne'
  have bound := product_bound hp hm hR
    (hs.mono fun y hy => hs.mono fun z hz => h y hy z hz)
  obtain ⟨i,j,k,l⟩ := LSV.probability_calibrated_ratio_moments v β hβ.le hav hi hp hm
  exact ⟨hi,hii,hM,hone,i,j,k.trans bound,l.trans bound⟩

/-- The section of the derivative inequality required on a fibre. Its
exceptional set depends on time and price, but not on the second draw. -/
def Bounds.OnSection (B : Bounds P D) (t x : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ᵐ y ∂ν, ∀ z ∈ d.I, d.V (t,x,y) / d.V (t,x,z) * D.l (t,x,y)^2 ≤
    B.C * (P.R (t,y) + P.R (t,z))

/-- Fubini gives a single exceptional set of time-price pairs for all
conditional densities. The second draw is universally quantified. -/
theorem Bounds.ae_onSection (B : Bounds P D) :
    ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂(volume : Measure ℝ),
      ∀ ν : Measure ℝ, ν ≪ volume.restrict d.I → B.OnSection t x ν := by
  have hd : MeasurableSet d.domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
  have he := (ae_restrict_iff' hd).mp B.entropy
  have ht := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) he
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ht] with t h
  intro ht'
  have hx := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) h
  filter_upwards [hx] with x hxy
  intro ν hν
  apply hν.ae_le
  change B.OnSection t x (volume.restrict d.I)
  unfold OnSection
  rw [ae_restrict_iff' d.isOpen.measurableSet]
  filter_upwards [hxy] with y hy
  intro hy' z hz
  have hh := hy ⟨ht',hy'⟩ z hz
  exact (le_add_of_nonneg_left (add_nonneg
    (add_nonneg (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (sq_nonneg _)) _)
      (sq_nonneg _)) (sq_nonneg _))).trans hh


/-- A price derivative may be large where V is small. Only the tilted
second moment, not a uniform bound on that derivative, enters the proof. -/
theorem Bounds.tilted_derivative (B : Bounds P D) {t : ℝ} (ht : t ∈ Icc 0 d.T)
    (x : ℝ) (hs : ∀ᵐ y ∂μ, y ∈ d.I) (hR : Integrable (fun y => P.R (t,y)) μ)
    (hl : B.OnSection t x μ) :
    Integrable (fun y => d.weight t x μ y * D.l (t,x,y)^2) μ ∧
    (∫ y, d.weight t x μ y * D.l (t,x,y)^2 ∂μ) ≤ 2 * B.C * (∫ y, P.R (t,y) ∂μ) := by
  let v := d.fibre t x
  let f := fun y => v y * D.l (t,x,y)^2
  have hf : Measurable f := (d.measurable_fibre t x).mul
    ((D.ml.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2)
  have hp : ∀ᵐ y ∂μ, 0 < v y := hs.mono fun y hy => d.V_pos t ht x y hy
  have h0 : ∀ᵐ y ∂μ, 0 ≤ f y := hp.mono fun _ hy => mul_nonneg hy.le (sq_nonneg _)
  have h : ∀ᵐ y ∂μ, ∀ z ∈ d.I, f y * (v z)⁻¹ ≤ B.C * (P.R (t,y) + P.R (t,z)) := by
    filter_upwards [hl] with y hy
    intro z hz
    rw [show f y * (v z)⁻¹ = d.V (t,x,y) / d.V (t,x,z) * D.l (t,x,y)^2 by
      unfold f v Model.fibre
      rw [div_eq_mul_inv, mul_right_comm]]
    exact hy z hz
  have hi : Integrable f μ := integrable_from_anchor (b := P.R (t,d.anchor)) (C := B.C)
    hf hR (inv_pos.mpr (d.V_pos t ht x _ d.anchor_mem))
    ((h0.and h).mono fun _ hy => ⟨hy.1, hy.2 d.anchor d.anchor_mem⟩)
  obtain ⟨_,_,hfull⟩ := B.normalized_moments B.h B.one_lt B.lt_max
  obtain ⟨hv,hvi,_⟩ := hfull t ht x μ inferInstance hs hR
  have hinv := LSV.probability_inverse_mean_le v hv hp hvi
  have bound := product_bound hi hvi hR (h.mono fun _ hy => hs.mono fun z hz => hy z hz)
  have he : (fun y => d.weight t x μ y * D.l (t,x,y)^2) =
      fun y => f y * (d.mean t x μ)⁻¹ := by
    funext y
    unfold Model.weight f v
    rw [div_eq_mul_inv, mul_right_comm]
  rw [he, integral_mul_const]
  exact ⟨hi.mul_const _, (mul_le_mul_of_nonneg_left hinv (integral_nonneg_of_ae h0)).trans bound⟩

end
end LSV.Interval
