/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SectionSobolevEnergy
import Foundations.MeasureTheory.ParametricPrimitive
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Passing from almost-everywhere convergence and a mixed gradient bound
to absolutely continuous sections and the mixed bound of the limit. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology Function
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

private theorem exists_measurable_section_derivative
    {E : Type*} [MeasurableSpace E] {a b : ℝ} (g : E × ℝ → ℝ) (hg : Measurable g) :
    ∃ G : E × ℝ → ℝ, Measurable G ∧ ∀ t (f : ℝ → ℝ), AbsolutelyContinuousOnInterval f a b →
      (fun x => g (t,x)) =ᵐ[volume.restrict (Icc a b)] f →
      (fun x => G (t,x)) =ᵐ[volume.restrict (Ioc a b)] deriv f := by
  let h := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hpos)
  let g₀ := (Prod.snd ⁻¹' Icc a b).indicator g
  let Δ := fun n (w : E × ℝ) => (g₀ (w.1, w.2 + h n) - g₀ w) / h n
  have hgm : Measurable g₀ := hg.indicator (measurable_snd measurableSet_Icc)
  have hΔm (n : ℕ) : Measurable (Δ n) :=
    ((hgm.comp (measurable_fst.prodMk (measurable_snd.add_const (h n)))).sub hgm).div_const _
  let P := fun w => liminf (fun n => ENNReal.ofReal (Δ n w)) atTop
  let N := fun w => liminf (fun n => ENNReal.ofReal (-Δ n w)) atTop
  have hPm : Measurable P := Measurable.liminf (fun n => (hΔm n).ennreal_ofReal)
  have hNm : Measurable N := Measurable.liminf (fun n => (hΔm n).neg.ennreal_ofReal)
  refine ⟨fun w => (P w).toReal - (N w).toReal, hPm.ennreal_toReal.sub hNm.ennreal_toReal, ?_⟩
  intro t f hf hfg
  have hab (hx : a < b) : uIcc a b = Icc a b := uIcc_of_le hx.le
  have he : (fun x => g₀ (t,x)) =ᵐ[volume] (Icc a b).indicator f :=
    (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 hfg
  have he' (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ),
      g₀ (t,x + h n) = (Icc a b).indicator f (x + h n) :=
    (measurePreserving_add_right volume (h n)).quasiMeasurePreserving.ae he
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne b),
    ae_restrict_of_ae hf.ae_differentiableAt, ae_restrict_of_ae he,
    ae_restrict_of_ae (ae_all_iff.2 he')] with x hx hxb hdiff he he'
  have hxb' := lt_of_le_of_ne hx.2 hxb
  have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
  have hder := hdiff (by simpa only [hab (hx.1.trans hxb')] using hxI)
  have hlim := hder.hasDerivAt.tendsto_slope_zero_right.comp ht'
  have hmem : ∀ᶠ n in atTop, x + h n ∈ Icc a b := by
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hxb'))] with n hn
    exact ⟨by linarith [hx.1, hpos n], by linarith⟩
  have hlim' : Tendsto (fun n => Δ n (t,x)) atTop (𝓝 (deriv f x)) := by
    apply hlim.congr'
    filter_upwards [hmem] with n hn
    change (h n)⁻¹ * (f (x + h n) - f x) = (g₀ (t,x + h n) - g₀ (t,x)) / h n
    rw [he, he' n, indicator_of_mem hxI, indicator_of_mem hn, div_eq_inv_mul]
  change (P (t,x)).toReal - (N (t,x)).toReal = deriv f x
  have hp : Tendsto (fun n => ENNReal.ofReal (Δ n (t,x))) atTop (𝓝 (ENNReal.ofReal (deriv f x))) :=
    (ENNReal.continuous_ofReal.tendsto (deriv f x)).comp hlim'
  have hn : Tendsto (fun n => ENNReal.ofReal (-Δ n (t,x))) atTop (𝓝 (ENNReal.ofReal (-deriv f x))) :=
    (ENNReal.continuous_ofReal.tendsto (-deriv f x)).comp hlim'.neg
  change (liminf (fun n => ENNReal.ofReal (Δ n (t,x))) atTop).toReal -
    (liminf (fun n => ENNReal.ofReal (-Δ n (t,x))) atTop).toReal = deriv f x
  rw [hp.liminf_eq, hn.liminf_eq]
  by_cases hx : 0 ≤ deriv f x
  · rw [ENNReal.toReal_ofReal hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), ENNReal.toReal_zero, sub_zero]
  · have hx' := le_of_not_ge hx
    rw [ENNReal.toReal_ofReal (neg_nonneg.mpr hx'), ENNReal.ofReal_of_nonpos hx', ENNReal.toReal_zero, zero_sub, neg_neg]

/-- Mixed Sobolev closure on a compact spatial interval. An almost-everywhere
limit of primitives with mixed derivative-energy bound has absolutely
continuous sections, a jointly measurable derivative, and the same mixed
bound. For the chapter, the power of the spatial energy is `r = 2/p`. -/
theorem _root_.DufetelleMath.Analysis.mixed_sobolev_primitive_closure
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {a b p r : ℝ} (hab : a < b) (hp : 1 < p) (hr : 0 < r)
    (D F : ℕ → E × ℝ → ℝ) (g : E × ℝ → ℝ) (hg : Measurable g)
    (hDm : ∀ n, Measurable (D n)) (hFm : ∀ n, Measurable (F n))
    (hF : ∀ᵐ t ∂ν, ∀ n, ∀ x ∈ Icc a b,
      F n (t,x) = F n (t,a) + ∫ z in a..x, D n (t,z))
    (hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto (fun n => F n (t,x)) atTop (𝓝 (g (t,x))))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞)
    (hC : ∀ n, (∫⁻ t, (∫⁻ z in Ioc a b, ENNReal.ofReal |D n (t,z)| ^ p) ^ r ∂ν) ≤ C) :
    ∃ f G : E × ℝ → ℝ, Measurable f ∧ Measurable G ∧
      (∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => f (t,x)) a b ∧
        (fun x => g (t,x)) =ᵐ[volume.restrict (Icc a b)] (fun x => f (t,x)) ∧
        (fun x => G (t,x)) =ᵐ[volume.restrict (Ioc a b)] deriv (fun x => f (t,x))) ∧
      (∫⁻ t, (∫⁻ z in Ioc a b, ENNReal.ofReal |G (t,z)| ^ p) ^ r ∂ν) ≤ C := by
  obtain ⟨G, hGm, hG⟩ := exists_measurable_section_derivative (a := a) (b := b) g hg
  let Eₙ := fun n t => ∫⁻ z in Ioc a b, ENNReal.ofReal |D n (t,z)| ^ p
  let L := fun t => liminf (fun n => Eₙ n t) atTop
  have hm (n : ℕ) : Measurable (Eₙ n) :=
    (((continuous_abs.measurable.comp (hDm n)).ennreal_ofReal).pow_const p).lintegral_prod_right'
  have hLm : Measurable L := Measurable.liminf hm
  have hpL (t : E) : L t ^ r = liminf (fun n => (Eₙ n t)^r) atTop := by
    change ENNReal.orderIsoRpow r hr (liminf (fun n => Eₙ n t) atTop) =
      liminf (fun n => ENNReal.orderIsoRpow r hr (Eₙ n t)) atTop
    refine OrderIso.liminf_apply _ ?_ ?_ ?_ ?_ <;> isBoundedDefault
  have hMi : (∫⁻ t, L t ^ r ∂ν) ≤ C := calc
    _ = ∫⁻ t, liminf (fun n => (Eₙ n t)^r) atTop ∂ν := lintegral_congr hpL
    _ ≤ liminf (fun n => ∫⁻ t, (Eₙ n t)^r ∂ν) atTop :=
      lintegral_liminf_le (fun n => (hm n).pow_const _)
    _ ≤ C := liminf_le_of_frequently_le' (.of_forall hC)
  have hLfin : ∀ᵐ t ∂ν, L t ≠ ∞ := by
    filter_upwards [ae_lt_top (hLm.pow_const r) (ne_top_of_le_ne_top hCfin hMi)] with t ht he
    rw [he, ENNReal.top_rpow_of_pos hr] at ht
    exact (lt_irrefl ∞ ht)
  have hsection : ∀ᵐ t ∂ν, ∃ f : ℝ → ℝ, Measurable f ∧ AbsolutelyContinuousOnInterval f a b ∧
      (fun x => g (t,x)) =ᵐ[volume.restrict (Icc a b)] f ∧
      (fun x => G (t,x)) =ᵐ[volume.restrict (Ioc a b)] deriv f ∧
      (∫⁻ z in Ioc a b, ENNReal.ofReal |G (t,z)| ^ p) ≤ L t := by
    filter_upwards [hF, hlim, hLfin] with t hF hlim hLfin
    have hmap : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
    obtain ⟨f, hfm, hfac, hfg, henergy⟩ := exists_ac_sobolev_representative_of_ae_primitive_energy_liminf
      hab hp (fun n x => D n (t,x)) (fun n x => F n (t,x)) (fun x => g (t,x))
      (fun n => (hDm n).comp hmap) (fun n => (hFm n).comp hmap) hF hlim hLfin
    have hGder := hG t f hfac hfg.symm
    have he := lintegral_congr_ae (hGder.mono (fun _ hx => congrArg (fun z : ℝ => ENNReal.ofReal |z| ^ p) hx))
    exact ⟨f, hfm, hfac, hfg.symm, hGder, he.trans_le henergy⟩
  let P := fun (w : E × ℝ) => ∫ x in a..w.2, G (w.1,x)
  have hPm : Measurable P := measurable_parametric_primitive a G hGm
  let K := fun t => (∫ x in Ioc a b, g (t,x) - P (t,x)) / (b-a)
  have hKm : Measurable K := ((hg.sub hPm).stronglyMeasurable.integral_prod_right'.measurable).div_const _
  let f := fun (w : E × ℝ) => K w.1 + P w
  refine ⟨f, G, (hKm.comp measurable_fst).add hPm, hGm, ?_, ?_⟩
  · filter_upwards [hsection] with t ⟨u, _, hu, hgu, hGu, _⟩
    have hP (x : ℝ) (hx : x ∈ Icc a b) : P (t,x) = u x - u a := by
      have hI : Ioc a x ⊆ Ioc a b := Ioc_subset_Ioc le_rfl hx.2
      have huax : AbsolutelyContinuousOnInterval u a x := by
        apply hu.mono
        rw [uIcc_of_le hx.1, uIcc_of_le hab.le]
        exact Icc_subset_Icc le_rfl hx.2
      have h := huax.integral_deriv_eq_sub
      unfold P
      rw [intervalIntegral.integral_of_le hx.1] at h ⊢
      exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hI hGu)).trans h
    have hC : K t = u a := by
      have he : (fun x => g (t,x) - P (t,x)) =ᵐ[volume.restrict (Ioc a b)] fun _ => u a := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hgu] with x hx hgu
        change g (t,x) = u x at hgu
        change g (t,x) - P (t,x) = u a
        rw [hgu, hP x (Ioc_subset_Icc_self hx)]
        ring
      dsimp only [K]
      rw [integral_congr_ae he, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
        measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      field_simp [(sub_pos.mpr hab).ne']
    have he : EqOn u (fun x => f (t,x)) (Icc a b) := by
      intro x hx
      change u x = K t + P (t,x)
      rw [hC, hP x hx]
      ring
    refine ⟨hu.congr (by simpa only [uIcc_of_le hab.le] using he),
      hgu.trans ((ae_restrict_mem measurableSet_Icc).mono he), ?_⟩
    refine hGu.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne b)] with x hx hxb
    have hi : Icc a b ∈ 𝓝 x := Icc_mem_nhds_iff.2 ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    have hh : u =ᶠ[𝓝 x] fun y => f (t,y) := Filter.Eventually.mono hi he
    exact Filter.EventuallyEq.deriv_eq hh
  · apply le_trans _ hMi
    apply lintegral_mono_ae
    exact hsection.mono (fun _ ⟨_, _, _, _, _, hE⟩ => ENNReal.rpow_le_rpow hE hr.le)

/-- The essential uniform-in-time spatial bound passes to the same
almost-everywhere limit by sectional Fatou. -/
theorem ae_spatial_energy_le_of_ae_limit
    {E : Type*} [MeasurableSpace E] (ν : Measure E) (J : Set ℝ) {p : ℝ} (hp : 0 < p)
    (F : ℕ → E × ℝ → ℝ) (f : E × ℝ → ℝ) (hFm : ∀ n, Measurable (F n))
    (hf : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, Tendsto (fun n => F n (t,x)) atTop (𝓝 (f (t,x))))
    (C : ℝ≥0∞) (hC : ∀ n, ∀ᵐ t ∂ν, (∫⁻ x in J, ENNReal.ofReal |F n (t,x)| ^ p) ≤ C) :
    ∀ᵐ t ∂ν, (∫⁻ x in J, ENNReal.ofReal |f (t,x)| ^ p) ≤ C := by
  have hφ : Continuous (fun x : ℝ => ENNReal.ofReal |x| ^ p) :=
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_abs)
  filter_upwards [hf, ae_all_iff.2 hC] with t ht hC
  have hmap : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
  have hpt : ∀ᵐ x ∂volume.restrict J, Tendsto (fun n => ENNReal.ofReal |F n (t,x)| ^ p) atTop
      (𝓝 (ENNReal.ofReal |f (t,x)| ^ p)) := ht.mono (fun _ hx => (hφ.tendsto _).comp hx)
  calc
    _ = ∫⁻ x in J, liminf (fun n => ENNReal.ofReal |F n (t,x)| ^ p) atTop :=
      lintegral_congr_ae (hpt.mono (fun _ hx => hx.liminf_eq.symm))
    _ ≤ liminf (fun n => ∫⁻ x in J, ENNReal.ofReal |F n (t,x)| ^ p) atTop :=
      lintegral_liminf_le (fun n => hφ.measurable.comp ((hFm n).comp hmap))
    _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hC)

end LSV
