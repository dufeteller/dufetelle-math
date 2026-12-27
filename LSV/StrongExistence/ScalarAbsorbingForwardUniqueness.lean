/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalParabolicEnergy
import LSV.StrongExistence.ScalarCumulativeEnergy
import LSV.ScalarResolventGronwall

/-! Marginal uniqueness for a scalar forward equation absorbed at the endpoints. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5500000

namespace LSV

/-- Two probability curves on a bounded interval with absorbing endpoints
have the same marginals if they solve the same uniformly elliptic interior
forward equation with the same initial law. -/
theorem scalar_absorbing_forward_laws_equal
    (q p : ℝ → ProbabilityMeasure ℝ) (hqC : Continuous q) (hpC : Continuous p)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (T l r A B c : ℝ) (hT : 0 < T) (hlr : l ≤ r) (hc : 0 < c)
    (hq : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(q t : Measure ℝ), x ∈ Icc l r)
    (hp : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(p t : Measure ℝ), x ∈ Icc l r)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc 0 A ∧ |b (t,x)| ≤ B)
    (hcJ : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo l r, c ≤ a (t,x))
    (hae : ∀ t, a (t,l)=0 ∧ a (t,r)=0 ∧ b (t,l)=0 ∧ b (t,r)=0)
    (hqEq : HasScalarWeakEquationWithDrift q a b T)
    (hpEq : HasScalarWeakEquationWithDrift p a b T) (h0 : q 0 = p 0) :
    ∀ t ∈ Icc 0 T, q t = p t := by
  let κ := volume.restrict (Ioc 0 T)
  let ξ := volume.restrict (Ioc l r)
  let F : ℝ × ℝ → ℝ := fun z => (q z.1 : Measure ℝ).real (Iio z.2)-(p z.1 : Measure ℝ).real (Iio z.2)
  let E := fun t => ∫ x,F (t,x)^2 ∂ξ
  obtain ⟨f,hfm,hfn,hf₂,hfs,hfd⟩ :=
    scalar_interior_occupation_exists_L2_density q hqC a b ha hb T A B c hT hc
      (Ioo l r) measurableSet_Ioo hAB hcJ hqEq
  obtain ⟨g,hgm,hgn,hg₂,hgs,hgd⟩ :=
    scalar_interior_occupation_exists_L2_density p hpC a b ha hb T A B c hT hc
      (Ioo l r) measurableSet_Ioo hAB hcJ hpEq
  let D := fun z => f z-g z
  let V := fun z => a z/2*D z
  let U := fun z => b z*D z
  have hD : Measurable D := hfm.sub hgm
  have hV : Measurable V := (ha.div_const 2).mul hD
  have hU : Measurable U := hb.mul hD
  have hF : Measurable F := (scalar_leftDistribution_joint_measurable q hqC).sub
    (scalar_leftDistribution_joint_measurable p hpC)
  have hFb (z : ℝ × ℝ) : |F z| ≤ 1 := by
    have hq₀ : 0 ≤ (q z.1 : Measure ℝ).real (Iio z.2) := measureReal_nonneg
    have hp₀ : 0 ≤ (p z.1 : Measure ℝ).real (Iio z.2) := measureReal_nonneg
    have hq₁ : (q z.1 : Measure ℝ).real (Iio z.2) ≤ 1 := measureReal_le_one
    have hp₁ : (p z.1 : Measure ℝ).real (Iio z.2) ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by dsimp [F]; linarith,by dsimp [F]; linarith⟩
  have hD₂ : MemLp D 2 (κ.prod ξ) :=
    (hf₂.sub hg₂).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hDom : ∀ᵐ z ∂κ.prod ξ, z.1 ∈ Ioc 0 T ∧ z.2 ∈ Ioc l r := by
    exact (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)).and
      (Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc))
  have hV₂ : MemLp V 2 (κ.prod ξ) := by
    refine hD₂.of_le_mul hV.aestronglyMeasurable (c := A/2) ?_
    filter_upwards [hDom] with z hz
    obtain ⟨ha',_⟩ := hAB _ (Ioc_subset_Icc_self hz.1) z.2
    rw [show V z = a z/2*D z from rfl,norm_mul,Real.norm_of_nonneg (div_nonneg ha'.1 (by norm_num))]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha'.2]) (norm_nonneg _)
  have hU₂ : MemLp U 2 (κ.prod ξ) := by
    refine hD₂.of_le_mul hU.aestronglyMeasurable (c := B) ?_
    filter_upwards [hDom] with z hz
    rw [show U z = b z*D z from rfl,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hAB _ (Ioc_subset_Icc_self hz.1) z.2).2 (norm_nonneg _)
  have hRep : ∀ᵐ t ∂κ, ∃ d : ℝ, (fun x => F (t,x)) =ᵐ[ξ] fun x => d+∫ y in x..r, -D (t,y) := by
    filter_upwards [hfd,hgd] with t hft hgt
    let d := (q t : Measure ℝ).real (Iio r)-(p t : Measure ℝ).real (Iio r)
    refine ⟨d,?_⟩
    have hfx : Measurable (fun x => f (t,x)) := hfm.comp (measurable_const.prodMk measurable_id)
    have hgx : Measurable (fun x => g (t,x)) := hgm.comp (measurable_const.prodMk measurable_id)
    have hfi := l2_density_integrable_of_finite_measure _ volume _ hfx (ae_of_all _ (fun x => hfn (t,x))) hft
    have hgi := l2_density_integrable_of_finite_measure _ volume _ hgx (ae_of_all _ (fun x => hgn (t,x))) hgt
    have hmem : ∀ᵐ x ∂ξ, x ∈ Ioo l r := by
      rw [show ξ = volume.restrict (Ioo l r) from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with x hx
    have hf' := scalar_leftDistribution_eq_rightPrimitive_of_interior_density _ _ hfx
      (fun x => hfn (t,x)) hft x hx
    have hg' := scalar_leftDistribution_eq_rightPrimitive_of_interior_density _ _ hgx
      (fun x => hgn (t,x)) hgt x hx
    dsimp only [F,D,d]
    rw [hf',hg',show (fun y => -(f (t,y)-g (t,y))) = (fun y => -f (t,y) - -g (t,y))
      from funext (fun _ => by ring)]
    have hi₁ : IntervalIntegrable (fun y => -f (t,y)) volume x r := hfi.neg.intervalIntegrable
    have hi₂ : IntervalIntegrable (fun y => -g (t,y)) volume x r := hgi.neg.intervalIntegrable
    rw [intervalIntegral.integral_sub hi₁ hi₂]
    ring
  have hE : Continuous E := scalar_leftDistribution_difference_energy_continuous q p hqC hpC l r
  have hHi : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x,(F (t,x)-F (s,x))*φ x ∂ξ) =
          -(∫ z : ℝ × ℝ,U z*φ z.2+V z*deriv φ z.2 ∂(volume.restrict (Ioc s t)).prod ξ) := by
    intro s hs t ht hst φ hφ hφc
    let G := fun z : ℝ × ℝ => a z/2*deriv φ z.2+b z*φ z.2
    let H := fun z : ℝ × ℝ => U z*φ z.2+V z*deriv φ z.2
    let Ψ := fun u => ∫ x,H (u,x) ∂ξ
    have hH_eq (z : ℝ × ℝ) : H z = D z*G z := by dsimp [H,D,G,U,V]; ring
    let e := fun u => (∫ x in Ioo l r,G (u,x) ∂(p u : Measure ℝ)) -
      (∫ x in Ioo l r,G (u,x) ∂(q u : Measure ℝ))
    have hφb := (hφc.isCompact_range hφ.continuous).isBounded
    have hφd := hφ.continuous_deriv (by simp)
    have hφdb := (hφc.deriv.isCompact_range hφd).isBounded
    obtain ⟨C,hC⟩ := hφb.exists_norm_le
    obtain ⟨C',hC'⟩ := hφdb.exists_norm_le
    have hI₀ : Integrable H (κ.prod ξ) := by
      apply Integrable.add
      · exact (hU₂.integrable (by norm_num)).mul_bdd
          (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
          (ae_of_all _ (fun z => hC _ ⟨z.2,rfl⟩))
      · exact (hV₂.integrable (by norm_num)).mul_bdd
          (hφd.measurable.comp measurable_snd).aestronglyMeasurable
          (ae_of_all _ (fun z => hC' _ ⟨z.2,rfl⟩))
    have hΨ : IntegrableOn Ψ (Ioc 0 T) := hI₀.integral_prod_left
    have he : e =ᵐ[κ] fun u => -Ψ u := by
      filter_upwards [hfd,hgd,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
        with u hfu hgu hu
      have hfm' : Measurable (fun x => f (u,x)) := hfm.comp (measurable_const.prodMk measurable_id)
      have hgm' : Measurable (fun x => g (u,x)) := hgm.comp (measurable_const.prodMk measurable_id)
      have hGd (v : ProbabilityMeasure ℝ) (w : ℝ × ℝ → ℝ)
          (hw : Measurable (fun x => w (u,x))) (hw₀ : ∀ x, 0 ≤ w (u,x))
          (hwo : ∀ x ∉ Ioo l r, w (u,x)=0)
          (hwm : (v : Measure ℝ).restrict (Ioo l r) = volume.withDensity (fun x => ENNReal.ofReal (w (u,x)))) :
          (∫ x in Ioo l r,G (u,x) ∂(v : Measure ℝ)) = ∫ x,w (u,x)*G (u,x) ∂ξ := by
        rw [hwm,integral_withDensity_eq_integral_toReal_smul (hw.ennreal_ofReal)
          (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
        simp only [smul_eq_mul,ENNReal.toReal_ofReal (hw₀ _)]
        rw [show ξ = volume.restrict (Ioo l r) from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          ← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (ae_of_all _ (fun x => by
          by_cases hx : x ∈ Ioo l r
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]
            change w (u,x)*G (u,x)=0
            rw [hwo x hx,zero_mul]))
      dsimp only [e]
      rw [hGd (p u) g hgm' (fun x => hgn (u,x)) (fun x => hgs (u,x)) hgu,
        hGd (q u) f hfm' (fun x => hfn (u,x)) (fun x => hfs (u,x)) hfu]
      have hGbd : ∃ K : ℝ, ∀ᵐ x ∂ξ, ‖G (u,x)‖ ≤ K := by
        refine ⟨A*C'/2+B*C,?_⟩
        apply ae_of_all
        intro x
        obtain ⟨haa,hbb⟩ := hAB u (Ioc_subset_Icc_self hu) x
        change ‖a (u,x)/2*deriv φ x+b (u,x)*φ x‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ a (u,x)/2 by linarith only [haa.1])]
        have h₁ := mul_le_mul (show a (u,x)/2 ≤ A/2 by linarith only [haa.2])
          (hC' _ ⟨x,rfl⟩) (norm_nonneg _) (by linarith only [haa.1,haa.2])
        have h₂ := mul_le_mul (by simpa only [Real.norm_eq_abs] using hbb : ‖b (u,x)‖ ≤ B)
          (hC _ ⟨x,rfl⟩) (norm_nonneg _) ((abs_nonneg _).trans hbb)
        linarith only [h₁,h₂]
      obtain ⟨K,hK⟩ := hGbd
      have hGm : Measurable (fun x => G (u,x)) :=
        (((ha.comp (measurable_const.prodMk measurable_id)).div_const 2).mul hφd.measurable).add
          ((hb.comp (measurable_const.prodMk measurable_id)).mul hφ.continuous.measurable)
      have hfi := l2_density_integrable_of_finite_measure _ volume _ hfm' (ae_of_all _ (fun x => hfn (u,x))) hfu
      have hgi := l2_density_integrable_of_finite_measure _ volume _ hgm' (ae_of_all _ (fun x => hgn (u,x))) hgu
      rw [← integral_sub (hgi.integrableOn.mul_bdd hGm.aestronglyMeasurable hK)
          (hfi.integrableOn.mul_bdd hGm.aestronglyMeasurable hK),← integral_neg]
      exact integral_congr_ae (ae_of_all _ (fun x => by dsimp [Ψ]; rw [hH_eq]; dsimp [D]; ring))
    have hBridge (u : ℝ) (hu : u ∈ Icc 0 T) :
        (∫ x,F (u,x)*φ x ∂ξ)-(∫ x,F (0,x)*φ x ∂ξ) = -∫ v in 0..u,Ψ v := by
      rw [← intervalIntegral.integral_neg]
      have hsub : Ioc 0 u ⊆ Ioc 0 T := fun v hv => ⟨hv.1,hv.2.trans hu.2⟩
      have he' := ae_restrict_of_ae_restrict_of_subset hsub he
      have hconv : (∫ v in 0..u,e v) = ∫ v in 0..u,-Ψ v := by
        exact intervalIntegral.integral_congr_ae_restrict (by rwa [uIoc_of_le hu.1])
      rw [← hconv]
      exact scalar_absorbing_cumulative_test q p a b hlr hq hp hae hqEq hpEq φ hφ ha hb A B
        (fun v hv x _ => by
          obtain ⟨haa,hbb⟩ := hAB v hv x
          exact ⟨by rw [abs_of_nonneg haa.1]; exact haa.2,hbb⟩) hqC hpC u hu
    have hsub : Ioc s t ⊆ Ioc 0 T := fun v hv => ⟨hs.1.trans_lt hv.1,hv.2.trans ht.2⟩
    have hIts : Integrable H ((volume.restrict (Ioc s t)).prod ξ) :=
      hI₀.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    rw [integral_prod H hIts,← intervalIntegral.integral_of_le hst]
    have hL (u : ℝ) : Integrable (fun x => F (u,x)*φ x) ξ := by
      refine (integrable_const C).mono' (((hF.comp (measurable_const.prodMk measurable_id)).mul
        hφ.continuous.measurable).aestronglyMeasurable) ?_
      apply ae_of_all
      intro x
      rw [norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (hFb _) (hC _ ⟨x,rfl⟩) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp_rw [sub_mul]
    rw [integral_sub (hL t) (hL s)]
    have hi (u : ℝ) (hu : u ∈ Icc 0 T) : IntervalIntegrable Ψ volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr
        (hΨ.mono_set (fun _ hv => ⟨hv.1,hv.2.trans hu.2⟩))
    change _ = -(∫ v in s..t,Ψ v)
    rw [← intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs)]
    linarith only [hBridge s hs,hBridge t ht]
  have hEnergy := scalar_interval_parabolic_energy T l r hT hlr F D V U hF hD hV hU hFb
    hE hD₂ hV₂ hU₂ hRep hHi
  have hE0 : E 0 = 0 := by simp [E,F,h0]
  have hE₀ (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ E t := integral_nonneg (fun _ => sq_nonneg _)
  have hEGr (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ (B^2/c)*(∫ s in 0..t,E s) := by
    have hL₂ : MemLp F 2 (κ.prod ξ) := MemLp.of_bound hF.aestronglyMeasurable 1
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hFb z))
    have hInt : IntegrableOn (fun s => -(∫ x,U (s,x)*F (s,x) ∂ξ) - ∫ x,V (s,x)*D (s,x) ∂ξ)
        (Ioc 0 T) := (hU₂.integrable_mul hL₂).integral_prod_left.neg.sub
          (hV₂.integrable_mul hD₂).integral_prod_left
    have hI : IntervalIntegrable (fun s => -(∫ x,U (s,x)*F (s,x) ∂ξ) - ∫ x,V (s,x)*D (s,x) ∂ξ) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hInt.mono_set (Ioc_subset_Ioc_right ht.2))
    have he := hEnergy t ht
    change E t-E 0 = 2*∫ s in 0..t, -(∫ x,U (s,x)*F (s,x) ∂ξ) -
      ∫ x,V (s,x)*D (s,x) ∂ξ at he
    rw [hE0,sub_zero] at he
    rw [he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_mono_ae (hI.const_mul 2).1 ((hE.intervalIntegrable 0 t).const_mul (B^2/c)).1
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (show Ioc 0 t ⊆ Ioc 0 T from fun _ hv => ⟨hv.1,hv.2.trans ht.2⟩)
        (hU₂.integrable_mul hL₂).prod_right_ae,
      ae_restrict_of_ae_restrict_of_subset (show Ioc 0 t ⊆ Ioc 0 T from fun _ hv => ⟨hv.1,hv.2.trans ht.2⟩)
        (hV₂.integrable_mul hD₂).prod_right_ae] with s hs hUF hVD
    have hUF' : Integrable (fun x => -(U (s,x)*F (s,x))) ξ := hUF.neg
    have hVD' : Integrable (fun x => V (s,x)*D (s,x)) ξ := hVD
    dsimp only [E]
    rw [← integral_neg,← integral_sub hUF' hVD',← integral_const_mul,← integral_const_mul]
    have hFi := (MemLp.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        1 (ae_of_all ξ (fun x => by simpa only [Real.norm_eq_abs] using hFb (s,x))) :
        MemLp (fun x => F (s,x)) 2 ξ).integrable_sq
    apply integral_mono_ae ((hUF'.sub hVD').const_mul 2) (hFi.const_mul (B^2/c))
    have hm : ∀ᵐ x ∂ξ, x ∈ Ioo l r := by
      rw [show ξ = volume.restrict (Ioo l r) from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hm] with x hx
    have hs' : s ∈ Ioc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have ha' := hcJ s hs' x hx
    have hb' := (hAB s (Ioc_subset_Icc_self hs') x).2
    have hB₀ : 0 ≤ B := (abs_nonneg _).trans hb'
    have hbs : b (s,x)^2 ≤ B^2 :=
      (sq_abs (b (s,x))) ▸ pow_le_pow_left₀ (abs_nonneg _) hb' 2
    change 2*(-(b (s,x)*D (s,x)*F (s,x))-(a (s,x)/2*D (s,x)*D (s,x))) ≤
      (B^2/c)*F (s,x)^2
    have hSq := sq_nonneg (c*D (s,x)+b (s,x)*F (s,x))
    have h₁ := mul_nonneg (sub_nonneg.mpr (hcJ s hs' x hx)) (sq_nonneg (D (s,x)))
    have h₂ := mul_nonneg (sub_nonneg.mpr hbs) (sq_nonneg (F (s,x)))
    have h₃ := mul_nonneg hc.le h₁
    rw [show B^2/c*F (s,x)^2 = (B^2*F (s,x)^2)/c by ring]
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hSq,h₂,h₃]
  have hZero := scalar_zero_of_integral_gronwall E T (B^2/c) hE hE₀ hEGr
  intro t ht
  apply scalar_probability_eq_of_leftDistribution_ae (q t) (p t) hlr (hq t ht) (hp t ht)
  have hFi := (MemLp.of_bound (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    1 (ae_of_all ξ (fun x => by simpa only [Real.norm_eq_abs] using hFb (t,x))) :
    MemLp (fun x => F (t,x)) 2 ξ).integrable_sq
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hFi).mp (hZero t ht)
  filter_upwards [hz] with x hx
  change F (t,x)^2 = 0 at hx
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)

end LSV
