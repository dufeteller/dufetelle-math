/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SectionSobolevModulus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-! Spatial energy lower semicontinuity under convergence of primitives.
Difference quotients only use deterministic Lebesgue integrals. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology Function
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

private theorem segment_mean_rpow_le_mean_gradient
    {p x h : ℝ} (hp : 1 < p) (hh : 0 < h) (D : ℝ → ℝ) (hD : Measurable D)
    (hi : IntervalIntegrable D volume x (x+h)) :
    ENNReal.ofReal |(∫ z in x..x+h, D z) / h| ^ p ≤
      (ENNReal.ofReal h)⁻¹ * ∫⁻ z in Ioc x (x+h), ENNReal.ofReal |D z| ^ p := by
  let ν := (volume : Measure ℝ).restrict (Ioc x (x+h))
  let U := ENNReal.ofReal h
  let Q := fun z => ENNReal.ofReal |D z|
  let E := ∫⁻ z, Q z ^ p ∂ν
  have hU₀ := (ENNReal.ofReal_pos.mpr hh).ne'
  have hUfin : U ≠ ∞ := ENNReal.ofReal_ne_top
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hconj := Real.HolderConjugate.conjExponent hp
  have hsum : 1 / p + 1 / Real.conjExponent p = 1 := by simpa [one_div] using hconj.inv_add_inv_eq_one
  have hQm : Measurable Q := (continuous_abs.measurable.comp hD).ennreal_ofReal
  have hInt : ENNReal.ofReal |∫ z in x..x+h, D z| ≤ ∫⁻ z, Q z ∂ν := by
    rw [intervalIntegral.integral_of_le (by linarith : x ≤ x + h), ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x ≤ x + h)).1 hi).abs
      (ae_of_all _ (fun z => abs_nonneg (D z)))]
    exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
  have hHold : (∫⁻ z, Q z ∂ν) ≤ E ^ (1 / p) * U ^ (1 / Real.conjExponent p) := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hQm.aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) ν)
    simpa only [Pi.mul_apply, mul_one, E, ν, ENNReal.one_rpow, lintegral_one,
      Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left, U] using H
  have hEq : U⁻¹ * (E ^ (1 / p) * U ^ (1 / Real.conjExponent p)) = (U⁻¹ * E) ^ (1 / p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hconj.one_div_nonneg, ENNReal.inv_rpow,
      mul_left_comm, show U⁻¹ = U ^ (-1 : ℝ) from (ENNReal.rpow_neg_one U).symm,
      ← ENNReal.rpow_add _ _ hU₀ hUfin,
      show -1 + 1 / Real.conjExponent p = -(1 / p) by linarith only [hsum],
      ENNReal.rpow_neg]
    exact mul_comm _ _
  have hs : ENNReal.ofReal |(∫ z in x..x+h, D z) / h| ≤ (U⁻¹ * E) ^ (1 / p) := by
    rw [abs_div, abs_of_pos hh, ENNReal.ofReal_div_of_pos hh, ENNReal.div_eq_inv_mul, ← hEq]
    exact mul_le_mul_right (hInt.trans hHold) _
  have h := ENNReal.rpow_le_rpow hs hp₀.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h

private theorem integrated_segment_means_le {a b h : ℝ} (hh : 0 < h)
    (D : ℝ → ℝ≥0∞) (hD : Measurable D) :
    (∫⁻ x in Ioc a (b-h), (ENNReal.ofReal h)⁻¹ * ∫⁻ z in Ioc x (x+h), D z) ≤ ∫⁻ z in Ioc a b, D z := by
  let S : Set (ℝ × ℝ) := {w | w.2 ∈ Ioc w.1 (w.1+h)}
  let G := fun z => (Ioc a b).indicator D z
  have hSm : MeasurableSet S := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const h))
  have hGm : Measurable G := hD.indicator measurableSet_Ioc
  let H := fun x z => S.indicator (fun w : ℝ × ℝ => G w.2) (x, z)
  have hHm : Measurable (Function.uncurry H) := (hGm.comp measurable_snd).indicator hSm
  have hH (x : ℝ) : H x = (Ioc x (x+h)).indicator G := by funext z; rfl
  have hH' (z : ℝ) : (fun x => H x z) = (Ico (z-h) z).indicator (fun _ => G z) := by
    funext x
    have he : z ∈ Ioc x (x+h) ↔ x ∈ Ico (z-h) z := by
      change x < z ∧ z ≤ x+h ↔ z-h ≤ x ∧ x < z
      exact ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩
    simp only [H, S, indicator_apply, mem_ofPred_eq, he]
  have hX (x : ℝ) (hx : x ∈ Ioc a (b-h)) :
      (∫⁻ z in Ioc x (x+h), D z) = ∫⁻ z, H x z := by
    rw [hH, lintegral_indicator measurableSet_Ioc]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro z hz
    have hza : z ∈ Ioc a b := ⟨hx.1.trans hz.1, by linarith [hz.2, hx.2]⟩
    exact (indicator_of_mem hza D).symm
  have hOuter : Measurable (fun x => ∫⁻ z, H x z) := hHm.lintegral_prod_right'
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun x hx => congrArg (fun z => (ENNReal.ofReal h)⁻¹ * z) (hX x hx)),
    lintegral_const_mul _ hOuter]
  calc
    _ ≤ (ENNReal.ofReal h)⁻¹ * (∫⁻ x, ∫⁻ z, H x z) :=
      mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = (ENNReal.ofReal h)⁻¹ * (∫⁻ z, ∫⁻ x, H x z) := by
      rw [lintegral_lintegral_swap hHm.aemeasurable]
    _ = (ENNReal.ofReal h)⁻¹ * (∫⁻ z, ENNReal.ofReal h * G z) := by
      congr 1
      apply lintegral_congr
      intro z
      rw [show (∫⁻ x, H x z) = ∫⁻ x, (Ico (z-h) z).indicator (fun _ => G z) x from congrArg _ (hH' z),
        lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ico, sub_sub_cancel, mul_comm]
    _ = _ := by
      rw [lintegral_const_mul _ hGm, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne'
        ENNReal.ofReal_ne_top, one_mul, lintegral_indicator measurableSet_Ioc]

/-- The spatial energy of every forward difference quotient of a primitive
is bounded by the energy of its derivative on the original interval. -/
theorem spatial_difference_quotient_energy_le
    {a b p h : ℝ} (hab : a ≤ b) (hp : 1 < p) (hh : 0 < h)
    (D F : ℝ → ℝ) (hDm : Measurable D) (hD : IntervalIntegrable D volume a b)
    (hF : ∀ x ∈ Icc a b, F x = F a + ∫ z in a..x, D z) :
    (∫⁻ x in Ioc a (b-h), ENNReal.ofReal |(F (x+h) - F x) / h| ^ p) ≤
      ∫⁻ z in Ioc a b, ENNReal.ofReal |D z| ^ p := by
  have hloc (x : ℝ) (hx : x ∈ Ioc a (b-h)) : ENNReal.ofReal |(F (x+h) - F x) / h| ^ p ≤
      (ENNReal.ofReal h)⁻¹ * ∫⁻ z in Ioc x (x+h), ENNReal.ofReal |D z| ^ p := by
    have hxa : x ∈ Icc a b := ⟨hx.1.le, by linarith [hx.2]⟩
    have hba : x+h ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hi (z : ℝ) (hz : z ∈ Icc a b) : IntervalIntegrable D volume a z :=
      hD.mono_set' (by rw [uIoc_of_le hz.1, uIoc_of_le hab]; exact Ioc_subset_Ioc le_rfl hz.2)
    rw [hF _ hba, hF _ hxa, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hi _ hba) (hi _ hxa)]
    exact segment_mean_rpow_le_mean_gradient hp hh D hDm ((hi _ hxa).symm.trans (hi _ hba))
  exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hloc)).trans
    (integrated_segment_means_le hh _ ((continuous_abs.measurable.comp hDm).ennreal_ofReal.pow_const _))

/-- The spatial energy of the derivative of a pointwise limit of
primitives is bounded by the same uniform energy. Neither derivative
convergence nor weak compactness is needed as an assumption. -/
theorem spatial_derivative_energy_le_of_primitive_limits
    {a b p : ℝ} (hab : a < b) (hp : 1 < p) (D F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hDm : ∀ n, Measurable (D n)) (hFm : ∀ n, Measurable (F n)) (hfm : Measurable f)
    (hD : ∀ n, IntervalIntegrable (D n) volume a b)
    (hF : ∀ n, ∀ x ∈ Icc a b, F n x = F n a + ∫ z in a..x, D n z)
    (hf : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hfac : AbsolutelyContinuousOnInterval f a b) (C : ℝ≥0∞)
    (hC : ∀ n, (∫⁻ z in Ioc a b, ENNReal.ofReal |D n z| ^ p) ≤ C) :
    (∫⁻ x in Ioc a b, ENNReal.ofReal |deriv f x| ^ p) ≤ C := by
  let e := fun (h : ℝ) (u : ℝ → ℝ) x => ENNReal.ofReal |(u (x+h) - u x) / h| ^ p
  have hp₀ : 0 ≤ p := (zero_lt_one.trans hp).le
  have hem (h : ℝ) (u : ℝ → ℝ) (hu : Measurable u) : Measurable (e h u) :=
    ((continuous_abs.measurable.comp (((hu.comp (measurable_id.add_const h)).sub hu).div_const h)).ennreal_ofReal).pow_const _
  have phi : Continuous (fun z : ℝ => ENNReal.ofReal |z| ^ p) :=
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_abs)
  have he (h : ℝ) (hh : 0 < h) : (∫⁻ x in Ioc a (b-h), e h f x) ≤ C := by
    have hpt : ∀ᵐ x ∂volume.restrict (Ioc a (b-h)), Tendsto (fun n => e h (F n) x) atTop (𝓝 (e h f x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxa : x ∈ Icc a b := ⟨hx.1.le, by linarith [hx.2]⟩
      have hba : x+h ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (phi.tendsto _).comp (((hf _ hba).sub (hf _ hxa)).div_const h)
    calc
      _ = ∫⁻ x in Ioc a (b-h), liminf (fun n => e h (F n) x) atTop :=
        lintegral_congr_ae (hpt.mono (fun _ hx => hx.liminf_eq.symm))
      _ ≤ liminf (fun n => ∫⁻ x in Ioc a (b-h), e h (F n) x) atTop :=
        lintegral_liminf_le (fun n => hem h (F n) (hFm n))
      _ ≤ _ := liminf_le_of_frequently_le' (.of_forall (fun n =>
        (spatial_difference_quotient_energy_le hab.le hp hh (D n) (F n) (hDm n) (hD n) (hF n)).trans (hC n)))
  let h := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hpos)
  let Q := fun n => (Ioc a (b - h n)).indicator (e (h n) f)
  have hQm (n : ℕ) : Measurable (Q n) := (hem (h n) f hfm).indicator measurableSet_Ioc
  have hQa : ∀ᵐ x ∂volume.restrict (Ioc a b),
      Tendsto (fun n => Q n x) atTop (𝓝 (ENNReal.ofReal |deriv f x| ^ p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hfac.ae_differentiableAt,
      ae_restrict_of_ae (volume.ae_ne b)] with x hx hxD hxb
    have hxD := hxD (by rw [uIcc_of_le hab.le]; exact ⟨hx.1.le, hx.2⟩)
    have hSlope := hxD.hasDerivAt.tendsto_slope_zero_right.comp ht'
    have hconv : Tendsto (fun n => e (h n) f x) atTop (𝓝 (ENNReal.ofReal |deriv f x| ^ p)) := by
      apply (phi.tendsto _).comp
      simpa only [smul_eq_mul, div_eq_inv_mul, Function.comp_def] using hSlope
    have hmem : ∀ᶠ n in atTop, x ∈ Ioc a (b - h n) := by
      have hxb' := lt_of_le_of_ne hx.2 hxb
      filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hxb'))] with n hn
      exact ⟨hx.1, by linarith⟩
    exact hconv.congr' (hmem.mono (fun n hn => (indicator_of_mem hn _).symm))
  calc
    _ = ∫⁻ x in Ioc a b, liminf (fun n => Q n x) atTop :=
      lintegral_congr_ae (hQa.mono (fun _ hx => hx.liminf_eq.symm))
    _ ≤ liminf (fun n => ∫⁻ x in Ioc a b, Q n x) atTop := lintegral_liminf_le hQm
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply (Eventually.of_forall ?_).frequently
      intro n
      have hsub : Ioc a (b - h n) ⊆ Ioc a b := Ioc_subset_Ioc le_rfl (sub_le_self _ (hpos n).le)
      change (∫⁻ x in Ioc a b, (Ioc a (b - h n)).indicator (e (h n) f) x) ≤ C
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
      exact he _ (hpos n)

/-- One-dimensional Sobolev closure for an almost-everywhere limit of
primitives. The limit has a measurable absolutely continuous representative
and satisfies the original bound for the spatial gradient energy. -/
theorem exists_ac_sobolev_representative_of_ae_primitive_energy_bound
    {a b p : ℝ} (hab : a < b) (hp : 1 < p) (D F : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hDm : ∀ n, Measurable (D n)) (hFm : ∀ n, Measurable (F n))
    (hF : ∀ n, ∀ x ∈ Icc a b, F n x = F n a + ∫ z in a..x, D n z)
    (hg : ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞)
    (hC : ∀ n, (∫⁻ z in Ioc a b, ENNReal.ofReal |D n z| ^ p) ≤ C) :
    ∃ f : ℝ → ℝ, Measurable f ∧ AbsolutelyContinuousOnInterval f a b ∧
      f =ᵐ[volume.restrict (Icc a b)] g ∧
      (∫⁻ x in Ioc a b, ENNReal.ofReal |deriv f x| ^ p) ≤ C := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpE := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hD (n : ℕ) : MemLp (D n) (ENNReal.ofReal p) (volume.restrict (uIoc a b)) := by
    have hm : AEStronglyMeasurable (D n) (volume.restrict (Ioc a b)) := (hDm n).aestronglyMeasurable
    rw [uIoc_of_le hab.le, memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hpE ENNReal.ofReal_ne_top hm]
    simpa only [ENNReal.toReal_ofReal hp₀.le, Real.enorm_eq_ofReal_abs] using
      ((hC n).trans_lt (lt_top_iff_ne_top.mpr hCfin))
  have hDint (n : ℕ) : IntervalIntegrable (D n) volume a b := by
    have h := hD n
    rw [uIoc_of_le hab.le] at h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
      (h.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le))
  have hCr (n : ℕ) : (∫ z in uIoc a b, ‖D n z‖ ^ p) ^ (1 / p) ≤ C.toReal ^ (1 / p) := by
    have hi := (hD n).integrable_norm_rpow hpE ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp₀.le, uIoc_of_le hab.le] at hi
    have hn : ∀ᵐ z ∂volume.restrict (Ioc a b), 0 ≤ ‖D n z‖ ^ p :=
      ae_of_all _ (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    have he := ofReal_integral_eq_lintegral_ofReal hi hn
    have he' : ENNReal.ofReal (∫ z in Ioc a b, ‖D n z‖ ^ p) =
        ∫⁻ z in Ioc a b, ENNReal.ofReal |D n z| ^ p := by
      rw [he]
      apply lintegral_congr
      intro z
      rw [Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le]
    have hR := ENNReal.toReal_mono hCfin (he'.trans_le (hC n))
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at hR
    rw [uIoc_of_le hab.le]
    exact Real.rpow_le_rpow (integral_nonneg_of_ae hn) hR (one_div_nonneg.mpr hp₀.le)
  have hF' (n : ℕ) (x : ℝ) (hx : x ∈ uIcc a b) := hF n x (by rwa [← uIcc_of_le hab.le])
  obtain ⟨f, hfac, hfg, hpoint⟩ := exists_ac_representative_of_ae_sobolev_primitive_limit
    hab hp D F g hD hCr hF' hg
  let f' := (Icc a b).piecewise f (fun _ => 0)
  have he : EqOn f' f (Icc a b) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hfc : ContinuousOn f (Icc a b) := by simpa only [uIcc_of_le hab.le] using hfac.continuousOn
  have hf'm : Measurable f' := hfc.measurable_piecewise continuousOn_const measurableSet_Icc
  have hf'ac : AbsolutelyContinuousOnInterval f' a b := by
    rw [absolutelyContinuousOnInterval_iff] at hfac ⊢
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := hfac ε hε
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    have hp := (mem_ofPred_eq.mp hE).1
    have heq : (∑ i ∈ Finset.range E.1, dist (f' (E.2 i).1) (f' (E.2 i).2)) =
        ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he (by simpa only [uIcc_of_le hab.le] using (hp i hi).1),
        he (by simpa only [uIcc_of_le hab.le] using (hp i hi).2)]
    rw [heq]
    exact hmod E hE hlen
  refine ⟨f', hf'm, hf'ac, ?_, ?_⟩
  · filter_upwards [hfg, ae_restrict_mem measurableSet_Icc] with x hx hxmem
    exact (he hxmem).trans hx
  · exact spatial_derivative_energy_le_of_primitive_limits hab hp D F f' hDm hFm hf'm hDint hF
      (fun x hx => by simpa only [he hx] using hpoint x hx) hf'ac C hC

/-- The spatial energy of the absolutely continuous representative is
bounded by the lower limit of the original spatial energies. The
subsequence can be chosen separately on each time section. -/
theorem exists_ac_sobolev_representative_of_ae_primitive_energy_liminf
    {a b p : ℝ} (hab : a < b) (hp : 1 < p) (D F : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hDm : ∀ n, Measurable (D n)) (hFm : ∀ n, Measurable (F n))
    (hF : ∀ n, ∀ x ∈ Icc a b, F n x = F n a + ∫ z in a..x, D n z)
    (hg : ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    let L := liminf (fun n => ∫⁻ z in Ioc a b, ENNReal.ofReal |D n z| ^ p) atTop
    L ≠ ∞ → ∃ f : ℝ → ℝ, Measurable f ∧ AbsolutelyContinuousOnInterval f a b ∧
      f =ᵐ[volume.restrict (Icc a b)] g ∧
      (∫⁻ x in Ioc a b, ENNReal.ofReal |deriv f x| ^ p) ≤ L := by
  intro L hL
  have hsub (C : ℝ≥0∞) (hLC : L < C) (hCfin : C ≠ ∞) :
      ∃ f : ℝ → ℝ, Measurable f ∧ AbsolutelyContinuousOnInterval f a b ∧
        f =ᵐ[volume.restrict (Icc a b)] g ∧
        (∫⁻ x in Ioc a b, ENNReal.ofReal |deriv f x| ^ p) ≤ C := by
    obtain ⟨k, hk, hkC⟩ := extraction_of_frequently_atTop
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hLC)
    exact exists_ac_sobolev_representative_of_ae_primitive_energy_bound hab hp (D ∘ k) (F ∘ k) g
      (fun n => hDm (k n)) (fun n => hFm (k n)) (fun n => hF (k n))
      (hg.mono (fun _ hx => hx.comp hk.tendsto_atTop)) C hCfin (fun n => (hkC n).le)
  obtain ⟨f, hfm, hfac, hfg, -⟩ := hsub (L + 1) (ENNReal.lt_add_right hL one_ne_zero)
    (ENNReal.add_ne_top.mpr ⟨hL, ENNReal.one_ne_top⟩)
  refine ⟨f, hfm, hfac, hfg, ?_⟩
  by_contra! hbad
  obtain ⟨C, hLC, hCf⟩ := exists_between hbad
  obtain ⟨f', -, hf'ac, hf'g, hC⟩ := hsub C hLC (ne_top_of_lt hCf)
  have he : EqOn f f' (Icc a b) := Measure.eqOn_Icc_of_ae_eq volume hab.ne (hfg.trans hf'g.symm)
    (by simpa only [uIcc_of_le hab.le] using hfac.continuousOn)
    (by simpa only [uIcc_of_le hab.le] using hf'ac.continuousOn)
  have hder : deriv f =ᵐ[volume.restrict (Ioc a b)] deriv f' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne b)] with x hx hxb
    have hi : Icc a b ∈ 𝓝 x := Icc_mem_nhds_iff.2 ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    have hh : f =ᶠ[𝓝 x] f' := Filter.Eventually.mono hi he
    exact Filter.EventuallyEq.deriv_eq hh
  have henergy : (∫⁻ x in Ioc a b, ENNReal.ofReal |deriv f x| ^ p) =
      ∫⁻ x in Ioc a b, ENNReal.ofReal |deriv f' x| ^ p :=
    lintegral_congr_ae (hder.mono (fun _ hx => congrArg (fun z : ℝ => ENNReal.ofReal |z| ^ p) hx))
  exact (not_lt_of_ge (henergy.trans_le hC)) hCf

end LSV
