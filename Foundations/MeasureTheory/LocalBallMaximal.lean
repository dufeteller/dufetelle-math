/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Measurability and the weak integral bound for the maximal average over
bounded rational radii on the real line. -/

open MeasureTheory Set Metric
open scoped ENNReal Function
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

/-- The superlevel set of nonnegative averages on balls of bounded radii
has measure bounded by the total mass times the Vitali enlargement factor. -/
theorem volume_large_ball_averages_le (f : ℝ → ℝ≥0∞) (R : ℝ) (a : ℝ≥0∞) :
    a * volume {x : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      a * volume (ball x r) < ∫⁻ y in ball x r, f y} ≤ 4 * ∫⁻ y, f y := by
  let E : Set (ℝ × ℝ) := {w | 0 < w.2 ∧ w.2 ≤ R ∧
    a * volume (ball w.1 w.2) < ∫⁻ y in ball w.1 w.2, f y}
  obtain ⟨U, hU, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball E
    Prod.fst Prod.snd R (fun w hw => hw.2.1) 4 (by norm_num)
  have hUct := hdisj.countable_of_nonempty_interior (fun w hw => by
    rw [isOpen_ball.interior_eq]
    exact ⟨w.1, mem_ball_self (hU hw).1⟩)
  let : Countable U := hUct.to_subtype
  let B : U → Set ℝ := fun w => ball w.val.1 w.val.2
  let Big : U → Set ℝ := fun w => ball w.val.1 (4 * w.val.2)
  have hsub : {x : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      a * volume (ball x r) < ∫⁻ y in ball x r, f y} ⊆ ⋃ j, Big j := by
    rintro x ⟨r, hr, hR, ha⟩
    obtain ⟨y, hy, hx⟩ := hcover (x,r) (show (x,r) ∈ E from ⟨hr, hR, ha⟩)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hx (mem_ball_self hr)⟩
  have hBig (j : U) : volume (Big j) = 4 * volume (B j) := by
    simp only [Big, B, Real.volume_ball]
    rw [show 2 * (4 * j.val.2) = 4 * (2 * j.val.2) by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hBs : Pairwise (Disjoint on B) := hdisj.subtype _ _
  calc
    _ ≤ a * volume (⋃ j, Big j) := by gcongr
    _ ≤ a * ∑' j, volume (Big j) := by gcongr; exact measure_iUnion_le Big
    _ = 4 * ∑' j, a * volume (B j) := by
      simp_rw [hBig, ENNReal.tsum_mul_left]
      ac_rfl
    _ ≤ 4 * ∑' j, ∫⁻ y in B j, f y := by
      gcongr with j
      exact (hU j.property).2.2.le
    _ = 4 * ∫⁻ y in ⋃ j, B j, f y := by
      rw [lintegral_iUnion (fun _ => measurableSet_ball) hBs]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Centered maximal function with an upper bound on the radii. Rational
radii suffice for comparison of intervals and make joint measurability direct. -/
noncomputable def localBallMaximal (R : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : ℚ, if 0 < (r : ℝ) ∧ (r : ℝ) ≤ R then
    (volume (ball x (r : ℝ)))⁻¹ * ∫⁻ y in ball x (r : ℝ), f y else 0

private theorem measurable_localBallMaximal_along {E : Type*} [MeasurableSpace E]
    (R : ℝ) (f : E × ℝ → ℝ≥0∞) (hf : Measurable f) (X : E → ℝ) (hX : Measurable X) :
    Measurable (fun z => localBallMaximal R (fun y => f (z, y)) (X z)) := by
  classical
  apply Measurable.iSup
  intro r
  by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) ≤ R
  · let A : Set (E × ℝ) := {z | z.2 ∈ ball (X z.1) (r : ℝ)}
    have hA : MeasurableSet A := measurableSet_lt ((continuous_dist.measurable).comp
      (measurable_snd.prodMk (hX.comp measurable_fst))) measurable_const
    have hL := (hf.indicator hA).lintegral_prod_right' (ν := volume)
    have he (z : E) : (∫⁻ y in ball (X z) (r : ℝ), f (z, y)) =
        ∫⁻ y, A.indicator f (z, y) := by
      rw [← lintegral_indicator measurableSet_ball]
      rfl
    simp only [hr, Real.volume_ball, he]
    exact measurable_const.mul hL
  · simpa only [hr, ite_false] using (measurable_const : Measurable (fun _ : E => (0 : ℝ≥0∞)))

/-- The maximal function respects joint measurability in an external time
or other measurable parameter. -/
theorem measurable_localBallMaximal {E : Type*} [MeasurableSpace E]
    (R : ℝ) (f : E × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : E × ℝ => localBallMaximal R (fun y => f (z.1, y)) z.2) :=
  measurable_localBallMaximal_along R (fun z : (E × ℝ) × ℝ => f (z.1.1, z.2))
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)) Prod.snd measurable_snd

/-- Weak type `(1,1)` for the bounded-radius maximal average. -/
theorem volume_localBallMaximal_superlevel (R : ℝ) (f : ℝ → ℝ≥0∞) (a : ℝ≥0∞) :
    a * volume {x | a < localBallMaximal R f x} ≤ 4 * ∫⁻ y, f y := by
  have hsub : {x | a < localBallMaximal R f x} ⊆ {x : ℝ | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      a * volume (ball x r) < ∫⁻ y in ball x r, f y} := by
    intro x hx
    change a < ⨆ r : ℚ, if 0 < (r : ℝ) ∧ (r : ℝ) ≤ R then
      (volume (ball x (r : ℝ)))⁻¹ * ∫⁻ y in ball x (r : ℝ), f y else 0 at hx
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hx
    by_cases hb : 0 < (r : ℝ) ∧ (r : ℝ) ≤ R
    · rw [ite_eq_left hb] at hr
      refine ⟨r, hb.1, hb.2, ?_⟩
      have hvol : volume (ball x (r : ℝ)) ≠ 0 := by
        rw [Real.volume_ball]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [hb.1]))
      have hfin : volume (ball x (r : ℝ)) ≠ ∞ := by
        rw [Real.volume_ball]
        exact ENNReal.ofReal_ne_top
      calc
        _ = volume (ball x (r : ℝ)) * a := mul_comm _ _
        _ < volume (ball x (r : ℝ)) * ((volume (ball x (r : ℝ)))⁻¹ * ∫⁻ y in ball x (r : ℝ), f y) :=
          by simpa only [mul_comm] using ENNReal.mul_lt_mul_left hvol hfin hr
        _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hvol hfin, one_mul]
    · rw [ite_eq_right hb] at hr
      exact (not_lt_of_ge (zero_le : 0 ≤ a) hr).elim
  exact le_trans (by gcongr) (volume_large_ball_averages_le f R a)

/-- Finite total mass implies finiteness of the bounded-radius maximal
average almost everywhere. -/
theorem localBallMaximal_ae_ne_top (R : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : (∫⁻ y, f y) ≠ ∞) : ∀ᵐ x ∂(volume : Measure ℝ), localBallMaximal R f x ≠ ∞ := by
  let A := {x | localBallMaximal R f x = ∞}
  have h (n : ℕ) : (n : ℝ≥0∞) * volume A ≤ 4 * ∫⁻ y, f y := by
    have hsub : A ⊆ {x | (n : ℝ≥0∞) < localBallMaximal R f x} := by
      intro x hx
      change localBallMaximal R f x = ∞ at hx
      change (n : ℝ≥0∞) < localBallMaximal R f x
      simp [hx]
    exact le_trans (by gcongr) (volume_localBallMaximal_superlevel R f n)
  have htop : ∞ * volume A ≤ 4 * ∫⁻ y, f y := by
    rw [← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    exact iSup_le h
  rw [show (fun x => localBallMaximal R f x ≠ ∞) = fun x => x ∉ A from rfl, ← measure_eq_zero_iff_ae_notMem]
  by_contra hn
  change volume A ≠ 0 at hn
  have hfin : (4 : ℝ≥0∞) * (∫⁻ y, f y) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hf
  rw [ENNReal.top_mul', ite_eq_right hn] at htop
  exact hfin (top_le_iff.mp htop)

/-- The `1/p`-th power of a maximal average has an `L¹` bound on every
bounded interval, provided the underlying nonnegative density has mass at
most one. This is the weak-type bound integrated over superlevels. -/
theorem lintegral_localBallMaximal_root_le_of_mass_le_one (R : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hmass : (∫⁻ y, f y) ≤ 1) {p : ℝ} (hp : 1 < p) (J : Set ℝ) :
    (∫⁻ x in J, localBallMaximal R f x ^ (1 / p)) ≤ volume J + 4 * ENNReal.ofReal (1 / (p - 1)) := by
  let A := localBallMaximal R f
  let ν := (volume : Measure ℝ).restrict J
  let g := fun x => (A x ^ (1 / p)).toReal
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hA : Measurable A := measurable_localBallMaximal_along R (fun z : ℝ × ℝ => f z.2)
    (hf.comp measurable_snd) id measurable_id
  have hg : Measurable g := (hA.pow_const _).ennreal_toReal
  have hfin : ∀ᵐ x ∂ν, A x ≠ ∞ := ae_restrict_of_ae
    (localBallMaximal_ae_ne_top R f (ne_top_of_le_ne_top ENNReal.one_ne_top hmass))
  have hEq : (fun x => A x ^ (1 / p)) =ᵐ[ν] fun x => ENNReal.ofReal (g x) :=
    hfin.mono (fun x hx => (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hx)).symm)
  rw [lintegral_congr_ae hEq, lintegral_eq_lintegral_meas_lt ν
    (ae_of_all _ (fun x => ENNReal.toReal_nonneg)) hg.aemeasurable]
  have htail (u : ℝ) (hu : 1 < u) : ν {x | u < g x} ≤ 4 * ENNReal.ofReal (u ^ (-p)) := by
    have hu₀ : 0 < u := zero_lt_one.trans hu
    let b := ENNReal.ofReal (u ^ p)
    have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu₀ _)).ne'
    have hbfin : b ≠ ∞ := ENNReal.ofReal_ne_top
    have hsub : {x | u < g x} ⊆ {x | b < A x} := by
      intro x hx
      change u < (A x ^ (1 / p)).toReal at hx
      have hA₁ : A x ^ (1 / p) ≠ ∞ := by
        intro he
        rw [he, ENNReal.toReal_top] at hx
        exact (not_lt_of_ge hu₀.le hx).elim
      have hlt : ENNReal.ofReal u < A x ^ (1 / p) := by
        rw [← ENNReal.ofReal_toReal hA₁]
        exact (ENNReal.ofReal_lt_ofReal_iff (hu₀.trans hx)).2 hx
      have h := ENNReal.rpow_lt_rpow hlt hp₀
      rw [ENNReal.ofReal_rpow_of_pos hu₀, ← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h
      exact h
    have hweak := volume_localBallMaximal_superlevel R f b
    have h : b * ν {x | u < g x} ≤ 4 := calc
      _ ≤ b * volume {x | b < A x} := by
        gcongr
        exact Measure.restrict_le_self
      _ ≤ 4 * (∫⁻ y, f y) := hweak
      _ ≤ 4 := by simpa only [mul_one] using (show 4 * (∫⁻ y, f y) ≤ 4 * 1 from by gcongr)
    have h' : ν {x | u < g x} ≤ 4 / b :=
      (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl hbfin)).2 (mul_comm b _ ▸ h)
    simpa only [b, div_eq_mul_inv, Real.rpow_neg hu₀.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hu₀ _)] using h'
  have hcut : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hcut, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, volume J := by
        apply lintegral_mono
        intro u
        exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)
      _ = _ := by simp [Real.volume_Ioc]
  · calc
      _ ≤ ∫⁻ u in Ioi (1 : ℝ), 4 * ENNReal.ofReal (u ^ (-p)) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun u hu => htail u hu))
      _ = _ := by
        rw [lintegral_const_mul 4 (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one)
          ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
            Real.rpow_nonneg (show (0 : ℝ) ≤ x from zero_le_one.trans (le_of_lt hx)) (-p)))]
        rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one, Real.one_rpow]
        rw [show -p + 1 = -(p - 1) by ring, div_neg, neg_div, neg_neg]

/-- Positive rescaling commutes with the maximal average. -/
theorem localBallMaximal_const_mul (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (c : ℝ≥0∞) (x : ℝ) :
    localBallMaximal R (fun y => c * f y) x = c * localBallMaximal R f x := by
  unfold localBallMaximal
  rw [ENNReal.mul_iSup]
  congr 1
  funext r
  split_ifs with hr
  · rw [lintegral_const_mul c hf, mul_left_comm]
  · rw [mul_zero]

/-- An integrable sectional mass yields a homogeneous bound up to the
addition of one inside the root. This can be integrated in time on a finite
horizon without requiring the sectional mass to be positive. -/
theorem lintegral_localBallMaximal_root_le (R : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hmass : (∫⁻ y, f y) ≠ ∞) {p : ℝ} (hp : 1 < p) (J : Set ℝ) :
    (∫⁻ x in J, localBallMaximal R f x ^ (1 / p)) ≤
      (1 + ∫⁻ y, f y) ^ (1 / p) * (volume J + 4 * ENNReal.ofReal (1 / (p - 1))) := by
  let c : ℝ≥0∞ := 1 + ∫⁻ y, f y
  let F := fun y => c⁻¹ * f y
  have hc : c ≠ 0 := ne_of_gt (zero_lt_one.trans_le (by simp [c]))
  have hcfin : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hmass⟩
  have hFm : Measurable F := measurable_const.mul hf
  have hFi : (∫⁻ y, F y) ≤ 1 := by
    rw [show (∫⁻ y, F y) = c⁻¹ * (∫⁻ y, f y) from lintegral_const_mul _ hf,
      ← ENNReal.inv_mul_cancel hc hcfin]
    gcongr
    simp [c]
  have he (x : ℝ) : localBallMaximal R f x = c * localBallMaximal R F x := by
    rw [show localBallMaximal R F x = c⁻¹ * localBallMaximal R f x from
      localBallMaximal_const_mul R f hf _ x, ← mul_assoc, ENNReal.mul_inv_cancel hc hcfin, one_mul]
  have hr : 0 ≤ 1 / p := one_div_nonneg.mpr (zero_lt_one.trans hp).le
  have hmF : Measurable (localBallMaximal R F) := measurable_localBallMaximal_along R
    (fun z : ℝ × ℝ => F z.2) (hFm.comp measurable_snd) id measurable_id
  simp_rw [he, ENNReal.mul_rpow_of_nonneg _ _ hr]
  rw [lintegral_const_mul _ (hmF.pow_const (1 / p))]
  gcongr
  exact lintegral_localBallMaximal_root_le_of_mass_le_one R F hFm hFi hp J

end LSV
