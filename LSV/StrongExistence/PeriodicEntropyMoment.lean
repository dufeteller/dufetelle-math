/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Marginal
import LSV.ScalarMomentErrorBounds

/-! The weak price derivative of the positive conditional moment with
price-dependent variance, used by Lemma 15.14. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
noncomputable section
namespace LSV.CommonMarginal

/-- The derivative of the conditional numerator as a periodic weak
derivative. Only integrability of the products is needed for this step.
In the entropy class the density gradient is initially only in L¹. -/
theorem periodic_variance_numerator_weak {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (v Vx p G : ℝ × (ℝ × ℝ) → ℝ)
    (hv : ∀ t ∈ Icc 0 T, ∀ y, ContDiff ℝ 1 (fun x => v (t,(x,y))) ∧
      Function.Periodic (fun x => v (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => v (t,(z,y))) (Vx (t,(x,y))) x)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (1,0))
    (hf : Integrable (fun z => v z*p z) (activeRectMeasure T Lx Ly))
    (hF : Integrable (fun z => v z*G z+Vx z*p z) (activeRectMeasure T Lx Ly)) :
    ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => ∫ y in Icc 0 Ly, v (t,(x,y))*p (t,(x,y)))
      (fun x => ∫ y in Icc 0 Ly,
        v (t,(x,y))*G (t,(x,y))+Vx (t,(x,y))*p (t,(x,y))) := by
  have hsections := Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres T Lx Ly hx hy p G hw)
  filter_upwards [hf.prod_right_ae,hF.prod_right_ae,hsections,ae_restrict_mem measurableSet_Ioc]
    with t ht ht' hsect hmem
  apply periodic_interval_weak_marginal _ _ _ _ ht ht'
  filter_upwards [hsect] with y hh
  obtain ⟨cs,ps,ds⟩ := hv t (Ioc_subset_Icc_self hmem) y
  have vs := periodic_interval_weak_of_ac Lx hx _ _ (fun x => v (t,(x,y))) Filter.EventuallyEq.rfl
    cs.contDiffOn.absolutelyContinuousOnInterval (by simpa only [zero_add] using ps 0) (ae_of_all _ ds)
  simpa only [add_comm,mul_comm] using vs.mul hh hx

/-- The conditional numerator and its weak derivative inherit the
(L²) bounds of the density and its price derivative. -/
theorem periodic_variance_numerator_weak_memLp_two {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (v Vx p G : ℝ × (ℝ × ℝ) → ℝ)
    (hjet : ∀ t ∈ Icc 0 T, ∀ y, ContDiff ℝ 1 (fun x => v (t,(x,y))) ∧
      Function.Periodic (fun x => v (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => v (t,(z,y))) (Vx (t,(x,y))) x)
    (hv : MemLp v ∞ (activeRectMeasure T Lx Ly)) (hVx : MemLp Vx ∞ (activeRectMeasure T Lx Ly))
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (hG : MemLp G 2 (activeRectMeasure T Lx Ly))
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (1,0)) :
    let A := fun w : ℝ × ℝ => ∫ y in Icc 0 Ly, v (w.1,(w.2,y))*p (w.1,(w.2,y))
    let B := fun w : ℝ × ℝ =>
      ∫ y in Icc 0 Ly, v (w.1,(w.2,y))*G (w.1,(w.2,y))+Vx (w.1,(w.2,y))*p (w.1,(w.2,y))
    MemLp A 2 (activePriceMeasure T Lx) ∧ MemLp B 2 (activePriceMeasure T Lx) ∧
      ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
        (fun x => A (t,x)) (fun x => B (t,x)) := by
  intro A B
  let f := fun z => v z*p z
  let F := fun z => v z*G z+Vx z*p z
  have vf : MemLp f 2 (activeRectMeasure T Lx Ly) := hv.mul hp
  have vF : MemLp F 2 (activeRectMeasure T Lx Ly) :=
    (hv.mul (r := 2) hG).add (hVx.mul hp)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  refine ⟨marginal_memLp_two _ _ _ (vf.comp_measurePreserving e),
    marginal_memLp_two _ _ _ (vF.comp_measurePreserving e),?_⟩
  refine periodic_variance_numerator_weak hx hy v Vx p G hjet hw
    (vf.integrable (by norm_num)) (vF.integrable (by norm_num))
/-- Differentiate the conditional numerator for smooth, price-dependent
variance. The derivative includes the price derivative of the variance. -/
theorem periodic_variance_numerator_weak_H1 {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (v : ℝ × (ℝ × ℝ) → ℝ) (hv : ContDiff ℝ ∞ v)
    (hvper : ∀ t y, Function.Periodic (fun x => v (t,(x,y))) Lx)
    (p G : ℝ × (ℝ × ℝ) → ℝ)
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (hG : MemLp G 2 (activeRectMeasure T Lx Ly))
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (1,0)) :
    let Vx := fun z => spatialTimeDerivative v (1,0) z
    let A := fun w : ℝ × ℝ => ∫ y in Icc 0 Ly, v (w.1,(w.2,y))*p (w.1,(w.2,y))
    let B := fun w : ℝ × ℝ =>
      ∫ y in Icc 0 Ly, v (w.1,(w.2,y))*G (w.1,(w.2,y))+Vx (w.1,(w.2,y))*p (w.1,(w.2,y))
    MemLp A 2 (activePriceMeasure T Lx) ∧ MemLp B 2 (activePriceMeasure T Lx) ∧
      ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
        (fun x => A (t,x)) (fun x => B (t,x)) := by
  intro Vx A B
  have hVx : Continuous Vx := (smooth_spatialTimeDerivative v hv (1,0)).continuous
  have hbounded (a : ℝ × (ℝ × ℝ) → ℝ) (ha : Continuous a) :
      MemLp a ∞ (activeRectMeasure T Lx Ly) := by
    obtain ⟨C,_,hb⟩ := continuous_active_rect_bound T Lx Ly a ha
    exact memLp_top_of_bound ha.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using hb)
  refine periodic_variance_numerator_weak_memLp_two hx hy v Vx p G ?_
    (hbounded v hv.continuous) (hbounded Vx hVx) hp hG hw
  intro t _ y
  have cs : ContDiff ℝ 1 (fun x => v (t,(x,y))) :=
    (hv.of_le (by simp)).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  refine ⟨cs,hvper t y,?_⟩
  intro x
  have e₁ : HasDerivAt (fun z => (t,(z,y))) (0,(1,0)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact (hv.differentiable (by simp) (t,(x,y))).hasFDerivAt.comp_hasDerivAt x e₁

/-- The periodic chain rule for the logarithm on a uniformly positive
weakly differentiable fibre. -/
theorem periodic_interval_weak_log {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (p D : ℝ → ℝ) (hw : HasPeriodicIntervalWeakDerivative L p D)
    (hp : ∀ᵐ x ∂volume.restrict (Icc 0 L), c ≤ p x) :
    HasPeriodicIntervalWeakDerivative L (fun x => Real.log (p x)) (fun x => D x/p x) := by
  obtain ⟨P,he,hac,hper,hd⟩ := hw.ac_representative hL
  have hPc : ContinuousOn P (Icc 0 L) := by
    simpa only [uIcc_of_le hL.le] using hac.continuousOn
  have hlow : ∀ x ∈ Icc 0 L, c ≤ P x := by
    have hh := continuous_interval_nonnegative_of_ae (fun x => P x-c) L hL (hPc.sub continuousOn_const)
      ((he.and hp).mono (fun x h => sub_nonneg.mpr (h.1 ▸ h.2)))
    exact fun x hx => sub_nonneg.mp (hh x hx)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hPc
  have hmap : MapsTo P (uIcc 0 L) (Icc c C) := by
    rw [uIcc_of_le hL.le]
    exact fun x hx => ⟨hlow x hx,hC (mem_image_of_mem P hx)⟩
  have hlog : ContDiffOn ℝ 1 Real.log (Icc c C) :=
    contDiffOn_id.log (fun x hx => (hc.trans_le hx.1).ne')
  obtain ⟨K,hK⟩ := hlog.exists_lipschitzOnWith (by simp) (convex_Icc c C) isCompact_Icc
  have hlogAC := hK.comp_absolutelyContinuousOnInterval hmap hac
  apply periodic_interval_weak_of_ac L hL _ _ (fun x => Real.log (P x))
    (he.mono (fun _ h => congrArg Real.log h)) hlogAC (by rw [hper])
  filter_upwards [hd,he,hp] with x hd he hp
  have hP : P x ≠ 0 := (hc.trans_le (he ▸ hp)).ne'
  simpa only [← he] using hd.log hP

/-- The calibrated conditional moment has a periodic weak derivative and
its logarithmic derivative is square integrable when the marginal is smooth,
uniformly positive and has bounded logarithmic derivative. -/
theorem periodic_entropy_moment_derivative {T Lx m V q₀ B₀ : ℝ} (hx : 0 < Lx)
    (hm : 0 < m) (hq₀ : 0 < q₀)
    (A B q Q : ℝ × ℝ → ℝ) (hi : MemLp B 2 (activePriceMeasure T Lx))
    (hw : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => A (t,x)) (fun x => B (t,x)))
    (hwq : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => q (t,x)) (fun x => Q (t,x)))
    (hA : AEStronglyMeasurable A (activePriceMeasure T Lx))
    (hq : AEStronglyMeasurable q (activePriceMeasure T Lx))
    (hQ : AEStronglyMeasurable Q (activePriceMeasure T Lx))
    (hb : ∀ᵐ w ∂activePriceMeasure T Lx,
      q₀ ≤ q w ∧ A w/q w ∈ Icc m V ∧ |Q w/q w| ≤ B₀) :
    let M := fun w => A w/q w
    let DM := fun w => B w/q w-M w*(Q w/q w)
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => DM (t,x)) ∧
        HasPeriodicIntervalWeakDerivative Lx (fun x => Real.log (M (t,x))) (fun x => DM (t,x)/M (t,x))) ∧
      MemLp DM 2 (activePriceMeasure T Lx) ∧
      MemLp (fun w => Real.log (M w)) 2 (activePriceMeasure T Lx) ∧
      MemLp (fun w => DM w/M w) 2 (activePriceMeasure T Lx) := by
  intro M DM
  have hq' := memLp_top_of_bound hq.aemeasurable.inv.aestronglyMeasurable q₀⁻¹ (hb.mono (fun w h => by
    change ‖(q w)⁻¹‖ ≤ q₀⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hq₀.le.trans h.1))]
    exact inv_anti₀ hq₀ h.1))
  have aM := (hA.aemeasurable.div hq.aemeasurable).aestronglyMeasurable
  have hM : MemLp M ∞ (activePriceMeasure T Lx) :=
    memLp_top_of_bound aM V (hb.mono (fun w h => (Real.norm_of_nonneg (hm.le.trans h.2.1.1)).le.trans h.2.1.2))
  have hM' := memLp_top_of_bound aM.aemeasurable.inv.aestronglyMeasurable m⁻¹ (hb.mono (fun w h => by
    change ‖(A w/q w)⁻¹‖ ≤ m⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans h.2.1.1))]
    exact inv_anti₀ hm h.2.1.1))
  have hQ' : MemLp (fun w => Q w/q w) 2 (activePriceMeasure T Lx) :=
    MemLp.of_bound (hQ.aemeasurable.div hq.aemeasurable).aestronglyMeasurable B₀
      (hb.mono (fun w h => h.2.2))
  have hDM : MemLp DM 2 (activePriceMeasure T Lx) := by
    have he : DM = fun w => B w*(q w)⁻¹-M w*(Q w/q w) :=
      funext (fun w => by simp only [DM, div_eq_mul_inv])
    rw [he]
    exact (hi.mul (r := 2) hq').sub (hM.mul hQ')
  refine ⟨?_,hDM,?_,?_⟩
  · filter_upwards [hw,hwq,Measure.ae_ae_of_ae_prod hb] with t ha hq ht
    have he := ha.div hq hx q₀ hq₀ (ht.mono (fun _ h => h.1))
    have hM : HasPeriodicIntervalWeakDerivative Lx (fun x => M (t,x)) (fun x => DM (t,x)) := by
      apply HasPeriodicIntervalWeakDerivative.congr he Filter.EventuallyEq.rfl
      filter_upwards [ht] with x hx
      dsimp only [M,DM]
      field_simp [(hq₀.trans_le hx.1).ne']
    exact ⟨hM,periodic_interval_weak_log hx hm _ _ hM (ht.mono (fun _ h => h.2.1.1))⟩
  · apply MemLp.of_bound (Real.measurable_log.comp_aemeasurable aM.aemeasurable).aestronglyMeasurable
      (max |Real.log m| |Real.log V|)
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (Real.log_le_log hm (hw.2.1.1)) (Real.log_le_log (hm.trans_le hw.2.1.1) hw.2.1.2)
  · simp only [div_eq_mul_inv]
    exact hDM.mul hM'


/-- The factor integral of the product of two L² fields is in L² on
the base when one field has a uniformly bounded fibre energy. -/
theorem fibre_inner_memLp_two {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (r G : X × Y → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hr : MemLp r 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν))
    (hbound : ∀ᵐ x ∂μ, (∫ y, (r (x,y))^2 ∂ν) ≤ Q) :
    MemLp (fun x => ∫ y, r (x,y)*G (x,y) ∂ν) 2 μ := by
  have hm := (hr.aestronglyMeasurable.mul hG.aestronglyMeasurable).integral_prod_right'
  apply (memLp_two_iff_integrable_sq hm).2
  apply (hG.integrable_sq.integral_prod_left.const_mul Q).mono' (hm.pow 2)
  filter_upwards [hbound,hr.integrable_sq.prod_right_ae,hG.integrable_sq.prod_right_ae,
    hr.aestronglyMeasurable.prodMk_left,hG.aestronglyMeasurable.prodMk_left]
    with x hbound hrx hGx hmrx hmGx
  have hrl := (memLp_two_iff_integrable_sq hmrx).2 hrx
  have hGl := (memLp_two_iff_integrable_sq hmGx).2 hGx
  have hh := integral_abs_mul_le_sqrt ν (fun y => r (x,y)) (fun y => G (x,y)) hrl hGl
  have hb : |∫ y, r (x,y)*G (x,y) ∂ν| ≤
      Real.sqrt Q*Real.sqrt (∫ y, (G (x,y))^2 ∂ν) := by
    refine abs_integral_le_integral_abs.trans ?_
    simp only [abs_mul]
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hQ,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hs
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hs

set_option maxHeartbeats 800000 in
/-- The conditional numerator belongs to the mixed Sobolev class under
the Fisher estimate of §15.7. Its derivative remains in L² after
integration in the factor variable even when the joint density
derivative is only in L¹. -/
theorem periodic_variance_numerator_weak_sqrt {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (v Vx p G : ℝ × (ℝ × ℝ) → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hv : ∀ t ∈ Icc 0 T, ∀ y, ContDiff ℝ 1 (fun x => v (t,(x,y))) ∧
      Function.Periodic (fun x => v (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => v (t,(z,y))) (Vx (t,(x,y))) x)
    (hvb : MemLp v ∞ (activeRectMeasure T Lx Ly))
    (hVxb : MemLp Vx ∞ (activeRectMeasure T Lx Ly))
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w)
    (hr : MemLp (fun w => Real.sqrt (p w)) 2 (activeRectMeasure T Lx Ly))
    (hG : MemLp G 2 (activeRectMeasure T Lx Ly))
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p (fun w => 2*Real.sqrt (p w)*G w) (1,0))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly p tx.1 tx.2 ≤ Q) :
    let A := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*p (tx.1,(tx.2,y))
    let D := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly,
      v (tx.1,(tx.2,y))*(2*Real.sqrt (p (tx.1,(tx.2,y)))*G (tx.1,(tx.2,y)))+
        Vx (tx.1,(tx.2,y))*p (tx.1,(tx.2,y))
    MemLp A 2 (activePriceMeasure T Lx) ∧ MemLp D 2 (activePriceMeasure T Lx) ∧
      ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
        (fun x => A (t,x)) (fun x => D (t,x)) := by
  intro A D
  let μ := activeRectMeasure T Lx Ly
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let r := fun w => Real.sqrt (p w)
  have hA := hvb.mul (r := 2) hp
  have hVG := hvb.mul (r := 2) hG
  have hXp := hVxb.mul (r := 2) hp
  have hqr : ∀ᵐ tx ∂activePriceMeasure T Lx, (∫ y, (r (tx.1,(tx.2,y)))^2 ∂ν) ≤ Q := by
    filter_upwards [hq,Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hn)] with tx hq hn
    have he : (∫ y, (r (tx.1,(tx.2,y)))^2 ∂ν) = priceMarginalDensity Ly p tx.1 tx.2 :=
      integral_congr_ae (hn.mono (fun y hy => Real.sq_sqrt hy))
    rwa [he]
  have hH := fibre_inner_memLp_two _ _ Q hQ (hr.comp_measurePreserving e)
    (hVG.comp_measurePreserving e) hqr
  have hI : Integrable (fun w => r w*(v w*G w)) μ := hr.integrable_mul hVG
  have hi : Integrable (fun w => v w*(2*r w*G w)+Vx w*p w) μ := by
    have he : (fun w => v w*(2*r w*G w)+Vx w*p w) =
        fun w => 2*(r w*(v w*G w))+Vx w*p w := by funext w; ring
    rw [he]
    exact (hI.const_mul 2).add (hXp.integrable (by norm_num))
  have he : D =ᵐ[activePriceMeasure T Lx] fun tx =>
      2*(∫ y, r (tx.1,(tx.2,y))*(v (tx.1,(tx.2,y))*G (tx.1,(tx.2,y))) ∂ν)+
        ∫ y, Vx (tx.1,(tx.2,y))*p (tx.1,(tx.2,y)) ∂ν := by
    have i₁ := (e.integrable_comp_of_integrable hI).prod_right_ae
    have i₂ := (e.integrable_comp_of_integrable (hXp.integrable (by norm_num))).prod_right_ae
    filter_upwards [i₁,i₂] with tx i₁ i₂
    change Integrable (fun y => r (tx.1,(tx.2,y))*(v (tx.1,(tx.2,y))*G (tx.1,(tx.2,y)))) ν at i₁
    change Integrable (fun y => Vx (tx.1,(tx.2,y))*p (tx.1,(tx.2,y))) ν at i₂
    have hh (y : ℝ) : v (tx.1,(tx.2,y))*(2*r (tx.1,(tx.2,y))*G (tx.1,(tx.2,y))) =
        2*(r (tx.1,(tx.2,y))*(v (tx.1,(tx.2,y))*G (tx.1,(tx.2,y)))) := by ring
    change (∫ y, v (tx.1,(tx.2,y))*(2*r (tx.1,(tx.2,y))*G (tx.1,(tx.2,y)))+
      Vx (tx.1,(tx.2,y))*p (tx.1,(tx.2,y)) ∂ν) = _
    simp_rw [hh]
    rw [integral_add (i₁.const_mul 2) i₂,integral_const_mul]
  have hD₁ : MemLp (fun tx : ℝ × ℝ =>
      2*(∫ y, r (tx.1,(tx.2,y))*(v (tx.1,(tx.2,y))*G (tx.1,(tx.2,y))) ∂ν)+
      ∫ y, Vx (tx.1,(tx.2,y))*p (tx.1,(tx.2,y)) ∂ν) 2 (activePriceMeasure T Lx) :=
    (hH.const_mul 2).add (marginal_memLp_two _ _ _ (hXp.comp_measurePreserving e))
  exact ⟨marginal_memLp_two _ _ _ (hA.comp_measurePreserving e), (memLp_congr_ae he).2 hD₁,
    periodic_variance_numerator_weak hx hy v Vx p _ hv hw (hA.integrable (by norm_num)) hi⟩


/-- A nonnegative joint weight with uniformly bounded fibre masses
preserves the integrability of a factor depending only on the base.
Using (p^2) gives the energy flux estimate, while using (p) gives
the drift estimate weighted by the density. -/
theorem integrable_fibre_weighted {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (F : X → ℝ) (P : X × Y → ℝ) (C : ℝ)
    (hF : Integrable F μ) (hP : AEStronglyMeasurable P (μ.prod ν))
    (hP₀ : 0 ≤ᵐ[μ.prod ν] P)
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => P (x,y)) ν)
    (hb : ∀ᵐ x ∂μ, (∫ y, P (x,y) ∂ν) ≤ C) :
    Integrable (fun w => F w.1*P w) (μ.prod ν) := by
  have hm := hF.aestronglyMeasurable.comp_fst.mul hP
  apply (integrable_prod_iff hm).2
  refine ⟨hi.mono (fun x hx => hx.const_mul (F x)),?_⟩
  apply (hF.norm.mul_const C).mono' (hm.norm.integral_prod_right')
  filter_upwards [hb,Measure.ae_ae_of_ae_prod hP₀] with x hx hnp
  have he : (∫ y, ‖F x*P (x,y)‖ ∂ν) = ‖F x‖ * (∫ y, P (x,y) ∂ν) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hnp] with y hy
    rw [norm_mul,Real.norm_of_nonneg hy]
  change ‖∫ y, ‖F x*P (x,y)‖ ∂ν‖ ≤ ‖F x‖ * C
  rw [he, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
    (integral_nonneg_of_ae hnp))]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- In (15.38), bounded (q) and the uniform conditional (L^2) norm
give a joint (L^2) product of (p) with any price-time field in (L^2),
in particular (m=\partial_x\log M). -/
theorem memLp_conditional_density_price_product {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (m q : X → ℝ) (p : X × Y → ℝ) (Q P : ℝ)
    (hm : MemLp m 2 μ) (hp : MemLp p 2 (μ.prod ν))
    (hq : ∀ᵐ x ∂μ, 0 < q x ∧ q x ≤ Q)
    (hπ : ∀ᵐ x ∂μ, (∫ y, (p (x,y)/q x)^2 ∂ν) ≤ P^2) :
    MemLp (fun w => m w.1*p w) 2 (μ.prod ν) := by
  have hmeas := hm.aestronglyMeasurable.comp_fst.mul hp.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas).2
  change Integrable (fun w : X × Y => (m w.1*p w)^2) (μ.prod ν)
  simp only [mul_pow]
  apply integrable_fibre_weighted (fun x => (m x)^2) (fun w => (p w)^2) (Q^2*P^2)
    hm.integrable_sq (hp.aestronglyMeasurable.pow 2)
    (ae_of_all _ (fun _ => sq_nonneg _)) hp.integrable_sq.prod_right_ae
  filter_upwards [hq,hπ] with x hq hπ
  have he : (∫ y, (p (x,y))^2 ∂ν) = (q x)^2*(∫ y, (p (x,y)/q x)^2 ∂ν) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by
      field_simp [hq.1.ne'])
  rw [he]
  exact mul_le_mul (pow_le_pow_left₀ hq.1.le hq.2 2) hπ
    (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

end LSV.CommonMarginal
