/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.LogRegularity

/-!
# Closure on a compact strip for Lemma 4

This argument applies to any approximating sequence of conditional
logarithms. The only required scalar estimate is a positive lower bound
on the strip. The factor model and a uniform gap play no role here.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

/-- F represents the logarithm of the normalized conditional moment at
finite rank and D its derivative. Convergence is given before taking logs. -/
theorem strip_log_limit {δ T K r c : ℝ} (hK : 0 < K) (hr : 1 < r) (hc : 0 < c)
    {q M : ℝ × ℝ → ℝ} (hM : Measurable M)
    (F D : ℕ → ℝ × ℝ → ℝ) (hm : ∀ n, Measurable (F n)) (hd : ∀ n, Measurable (D n))
    (hpr : ∀ᵐ t ∂volume.restrict (Icc δ T), ∀ n, ∀ x ∈ Icc (-K) K,
      F n (t,x) = F n (t,-K) + ∫ z in -K..x, D n (t,z))
    (hlim : ∀ᵐ t ∂volume.restrict (Icc δ T), ∀ᵐ x ∂volume.restrict (Icc (-K) K),
      c ≤ q (t,x) ∧ 0 < M (t,x) ∧
        Tendsto (fun n => exp (F n (t,x))) atTop (𝓝 (M (t,x))))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hE : ∀ n, (∫⁻ t in Icc δ T, ∫⁻ x in Icc (-K) K, ENNReal.ofReal (q (t,x)) *
      (ENNReal.ofReal |F n (t,x)| ^ r + ENNReal.ofReal |D n (t,x)| ^ r)) ≤ C) :
    Interval.LogRegular T M δ K r := by
  let ν := (volume : Measure ℝ).restrict (Icc δ T)
  let J := Icc (-K) K
  let e (z : ℝ) := ENNReal.ofReal |z| ^ r
  let b := ENNReal.ofReal c
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hb' : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hb) hC
  have h (n : ℕ) : (∫⁻ t, ∫⁻ x in J, e (F n (t,x)) + e (D n (t,x)) ∂volume ∂ν) ≤ b⁻¹*C := by
    refine le_trans ?_ (mul_le_mul_right (hE n) (b⁻¹))
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hb)]
    apply lintegral_mono_ae
    filter_upwards [hlim] with t ht
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hb)]
    apply lintegral_mono_ae
    filter_upwards [ht] with x hx
    rw [← mul_assoc]
    exact le_mul_of_one_le_left' ((ENNReal.inv_mul_cancel hb hb').symm.le.trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx.1) _))
  have hl : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J,
      Tendsto (fun n => F n (t,x)) atTop (𝓝 (log (M (t,x)))) := by
    filter_upwards [hlim] with t ht
    filter_upwards [ht] with x hx
    simpa only [Function.comp_def,log_exp] using
      (Real.continuousAt_log hx.2.1.ne').tendsto.comp hx.2.2
  have he : Continuous e :=
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_abs)
  constructor
  · have hm' (n : ℕ) : Measurable (fun t => ∫⁻ x in J, e (F n (t,x))) :=
      (he.measurable.comp (hm n)).lintegral_prod_right'
    refine ne_top_of_le_ne_top hfin (le_trans ?_ ((lintegral_liminf_le (μ := ν) (u := atTop) hm').trans
      (liminf_le_of_frequently_le' (.of_forall fun n => le_trans ?_ (h n)))))
    · apply lintegral_mono_ae
      filter_upwards [hl] with t ht
      have hmap : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
      refine le_trans (le_of_eq ?_) (lintegral_liminf_le
        (fun n => he.measurable.comp ((hm n).comp hmap)) (μ := volume.restrict J))
      exact lintegral_congr_ae (ht.mono fun _ hx => ((he.tendsto _).comp hx).liminf_eq.symm)
    · exact lintegral_mono fun _ => lintegral_mono fun _ => le_add_right le_rfl
  have hi (n : ℕ) : (∫⁻ t, (∫⁻ z in Ioc (-K) K, e (D n (t,z))) ^ (1:ℝ) ∂ν) ≤ b⁻¹*C := by
    simp only [ENNReal.rpow_one]
    refine le_trans ?_ (h n)
    exact lintegral_mono fun _ => (lintegral_mono_set Ioc_subset_Icc_self).trans
      (lintegral_mono fun _ => le_add_left le_rfl)
  obtain ⟨f,g,hf,hg,ha,hbnd⟩ := DufetelleMath.Analysis.mixed_sobolev_primitive_closure
    ν (neg_lt_self hK) hr zero_lt_one D F (fun w => log (M w)) hM.log hd hm hpr hl
    _ hfin hi
  simp only [ENNReal.rpow_one] at hbnd
  exact ⟨f,g,hf,hg,ha,ne_top_of_le_ne_top hfin hbnd⟩

end
end LSV.Calibration.V5
