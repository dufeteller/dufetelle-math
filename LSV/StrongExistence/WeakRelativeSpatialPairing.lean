/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeakTorusFullFibres
import LSV.StrongExistence.RelativeFluxPairing

/-! Spatial integration by parts for the weak comparison quotient.
The scalar fibre rules apply in both directions through periodic slicing. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- The periodic weak integration-by-parts identity extends to an
absolutely continuous test with matching traces. -/
theorem HasPeriodicIntervalWeakDerivative.pair_ac {L : ℝ} {p D : ℝ → ℝ}
    (hp : HasPeriodicIntervalWeakDerivative L p D) (hL : 0 < L)
    (J : ℝ → ℝ) (hJ : AbsolutelyContinuousOnInterval J 0 L) (hpJ : J L=J 0) :
    (∫ x in Icc 0 L, p x*deriv J x)=-(∫ x in Icc 0 L, D x*J x) := by
  obtain ⟨P,he,hP,hPt,hd⟩ := hp.ac_representative hL
  have hb := hP.integral_mul_deriv_eq_deriv_mul hJ
  rw [hPt,hpJ,sub_self,zero_sub,intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at hb
  have hv : (∫ x in Icc 0 L, P x*deriv J x)=∫ x in Icc 0 L, p x*deriv J x :=
    integral_congr_ae (he.mono (fun x hx => by dsimp; rw [hx]))
  have hD : (∫ x in Icc 0 L, deriv P x*J x)=∫ x in Icc 0 L, D x*J x :=
    integral_congr_ae (hd.mono (fun x hx => by dsimp; rw [hx.deriv]))
  rwa [hv,hD] at hb

/-- The square-root gradients give the weak derivatives of the original
density, without dividing by the square root on its zero set. -/
theorem HasPeriodicIntervalWeakDerivative.square {L : ℝ} {r G : ℝ → ℝ}
    (hr : HasPeriodicIntervalWeakDerivative L r G) (hL : 0 < L) :
    HasPeriodicIntervalWeakDerivative L (fun x => (r x)^2) (fun x => 2*r x*G x) := by
  convert hr.mul hr hL using 1 <;> funext x <;> ring

/-- The weak gradient of a nonnegative periodic fibre vanishes on its
zero set. The minimum argument is applied to its absolutely continuous
representative in the interior, which has full cell measure. -/
theorem HasPeriodicIntervalWeakDerivative.zero_set {L : ℝ} {r G : ℝ → ℝ}
    (hr : HasPeriodicIntervalWeakDerivative L r G) (hL : 0 < L)
    (hn : ∀ᵐ x ∂volume.restrict (Icc 0 L), 0 ≤ r x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 L), r x=0 → G x=0 := by
  obtain ⟨R,he,hR,_,hd⟩ := hr.ac_representative hL
  have hc : ContinuousOn R (Icc 0 L) := by simpa only [uIcc_of_le hL.le] using hR.continuousOn
  have hnR : ∀ᵐ x ∂volume.restrict (Icc 0 L), 0 ≤ R x := by
    filter_upwards [he,hn] with x hex hnx
    rwa [← hex]
  have hnR' := continuous_interval_nonnegative_of_ae R L hL hc hnR
  have hm : ∀ᵐ x ∂volume.restrict (Icc 0 L), x ∈ Ioo 0 L := by
    rw [← restrict_Ioc_eq_restrict_Icc,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [he,hd,hm] with x hex hdx hmx
  intro hzero
  have hz : R x=0 := hex.symm.trans hzero
  have hmin : IsLocalMin R x := by
    filter_upwards [Icc_mem_nhds hmx.1 hmx.2] with y hy
    exact hz ▸ hnR' y hy
  exact hmin.hasDerivAt_eq_zero hdx

/-- The zero-set identity for a weak factor derivative, transported from
the periodic fibres to the same space-time measure. -/
theorem periodic_factor_weak_derivative_zero_set {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (r G : ℝ × (ℝ × ℝ) → ℝ)
    (hr : HasPeriodicSpaceTimeWeakDerivative T Lx Ly r G (0,1))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ r w) :
    ∀ᵐ w ∂activeRectMeasure T Lx Ly, r w=0 → G w=0 := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hs : ∀ᵐ tx ∂activePriceMeasure T Lx, ∀ᵐ y ∂volume.restrict (Icc 0 Ly), 0 ≤ r (tx.1,(tx.2,y)) :=
    Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hn)
  have he : ∀ᵐ tx ∂activePriceMeasure T Lx, ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      r (tx.1,(tx.2,y))=0 → G (tx.1,(tx.2,y))=0 := by
    filter_upwards [hs,periodic_factor_full_weak_fibres T Lx Ly hx hy r G hr] with tx hs htx
    exact htx.zero_set hy hs
  obtain ⟨r',hr',hrr'⟩ := hr.1.aemeasurable
  obtain ⟨G',hG',hGG'⟩ := hr.2.1.aemeasurable
  have ha := e.quasiMeasurePreserving.ae hrr'
  have hb := e.quasiMeasurePreserving.ae hGG'
  have hea : ∀ᵐ tx ∂activePriceMeasure T Lx, ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      r' (tx.1,(tx.2,y))=0 → G' (tx.1,(tx.2,y))=0 := by
    filter_upwards [he,Measure.ae_ae_of_ae_prod ha,Measure.ae_ae_of_ae_prod hb] with tx he' h₁ h₂
    filter_upwards [he',h₁,h₂] with y he'' h₁' h₂'
    change r (tx.1,(tx.2,y))=r' (tx.1,(tx.2,y)) at h₁'
    change G (tx.1,(tx.2,y))=G' (tx.1,(tx.2,y)) at h₂'
    rwa [← h₁',← h₂']
  have hb' : MeasurableSet {w : (ℝ × ℝ) × ℝ |
      r' (w.1.1,(w.1.2,w.2))=0 → G' (w.1.1,(w.1.2,w.2))=0} := by
    classical
    have hrm : MeasurableSet {w : (ℝ × ℝ) × ℝ | r' (w.1.1,(w.1.2,w.2))=0} :=
      measurableSet_eq_fun (hr'.comp MeasurableEquiv.prodAssoc.measurable) measurable_const
    have hGm : MeasurableSet {w : (ℝ × ℝ) × ℝ | G' (w.1.1,(w.1.2,w.2))=0} :=
      measurableSet_eq_fun (hG'.comp MeasurableEquiv.prodAssoc.measurable) measurable_const
    convert hrm.compl.union hGm using 1
    ext w
    simp [imp_iff_not_or]
  have haf := (Measure.ae_prod_iff_ae_ae hb').2 hea
  have haf' := e.symm.quasiMeasurePreserving.ae haf
  filter_upwards [hrr',hGG',haf'] with w h₁ h₂ h₃
  change r' w=0 → G' w=0 at h₃
  rwa [h₁,h₂]

/-- The same zero-set identity in the price direction. -/
theorem periodic_price_weak_derivative_zero_set {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (r G : ℝ × (ℝ × ℝ) → ℝ)
    (hr : HasPeriodicSpaceTimeWeakDerivative T Lx Ly r G (1,0))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ r w) :
    ∀ᵐ w ∂activeRectMeasure T Lx Ly, r w=0 → G w=0 := by
  have hw := periodic_factor_weak_derivative_zero_set hy hx (r ∘ torusSpaceTimeSwap)
    (G ∘ torusSpaceTimeSwap) (periodic_weak_derivative_swap T Lx Ly r G _ hr)
    ((torusSpaceTimeSwap_measurePreserving T Ly Lx).quasiMeasurePreserving.ae hn)
  have hh := (torusSpaceTimeSwap_measurePreserving T Lx Ly).quasiMeasurePreserving.ae hw
  simpa only [Function.comp_apply,torusSpaceTimeSwap_involutive] using hh

/-- The factor-fibre weak equations reassemble into the distributional
derivative on the cylinder. -/
theorem periodic_factor_weak_of_fibres {T Lx Ly : ℝ} (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hD : Integrable D (activeRectMeasure T Lx Ly))
    (hf : ∀ᵐ tx ∂activePriceMeasure T Lx, HasPeriodicIntervalWeakDerivative Ly
      (fun y => p (tx.1,(tx.2,y))) (fun y => D (tx.1,(tx.2,y)))) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1) := by
  refine ⟨hp,hD,?_⟩
  intro φ
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hi := periodicTimeTest_product_integrable T Lx Ly _ hD _ φ.property.1.continuous
  have hj := periodicTimeTest_product_integrable T Lx Ly _ hp _
    (periodicTimeTest_derivative_continuous φ (0,1))
  have hi' := hm.integrable_comp_of_integrable hi
  have hj' := hm.integrable_comp_of_integrable hj
  have ehi := integral_prod _ hi'
  have ehj := integral_prod _ hj'
  dsimp only [Function.comp_apply] at ehi ehj
  unfold activeRectMeasure rectangleMeasure
  rw [← hm.integral_comp' (fun w => D w*φ w),
    ← hm.integral_comp' (fun w => p w*periodicTimeTestDerivative Lx Ly (0,1) φ w),
    ehi,ehj,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hf] with tx htx
  have c := φ.property.1.comp ((contDiff_const (c := tx.1)).prodMk
    ((contDiff_const (c := tx.2)).prodMk contDiff_id))
  have h := htx.2.2 (fun y => φ (tx.1,(tx.2,y))) c
    (by simpa only [zero_add] using (φ.property.2 tx.1).2 tx.2 0)
  simp_rw [periodic_factor_test_fibre_derivative] at h
  exact h

/-- Reassemble the price-fibre weak equations by the same coordinate
transport used in periodic slicing. -/
theorem periodic_price_weak_of_fibres {T Lx Ly : ℝ} (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hD : Integrable D (activeRectMeasure T Lx Ly))
    (hf : ∀ᵐ ty ∂activePriceMeasure T Ly, HasPeriodicIntervalWeakDerivative Lx
      (fun x => p (ty.1,(x,ty.2))) (fun x => D (ty.1,(x,ty.2)))) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0) := by
  have hm := torusSpaceTimeSwap_measurePreserving T Ly Lx
  have h := periodic_factor_weak_of_fibres (p ∘ torusSpaceTimeSwap) (D ∘ torusSpaceTimeSwap)
    (hm.integrable_comp_of_integrable hp) (hm.integrable_comp_of_integrable hD) hf
  have hh := periodic_weak_derivative_swap T Ly Lx _ _ (0,1) h
  simpa only [Function.comp_apply,torusSpaceTimeSwap_involutive,Prod.swap] using hh

/-- The factor derivative of a squared L² root is the original weighted
weak derivative on the space-time cylinder. -/
theorem periodic_factor_weak_square {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (r G : ℝ × (ℝ × ℝ) → ℝ)
    (hr : HasPeriodicSpaceTimeWeakDerivative T Lx Ly r G (0,1))
    (hr₂ : MemLp r 2 (activeRectMeasure T Lx Ly))
    (hG₂ : MemLp G 2 (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => (r w)^2) (fun w => 2*r w*G w) (0,1) := by
  have hi := (hr₂.integrable_mul hG₂).const_mul 2
  exact periodic_factor_weak_of_fibres _ _ hr₂.integrable_sq
    (by simpa only [Pi.mul_apply,mul_assoc] using hi)
    ((periodic_factor_full_weak_fibres T Lx Ly hx hy r G hr).mono
      (fun _ hw => hw.square hy))

theorem periodic_price_weak_square {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (r G : ℝ × (ℝ × ℝ) → ℝ)
    (hr : HasPeriodicSpaceTimeWeakDerivative T Lx Ly r G (1,0))
    (hr₂ : MemLp r 2 (activeRectMeasure T Lx Ly))
    (hG₂ : MemLp G 2 (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => (r w)^2) (fun w => 2*r w*G w) (1,0) := by
  have hm := torusSpaceTimeSwap_measurePreserving T Ly Lx
  have hf := periodic_factor_weak_square hy hx (r ∘ torusSpaceTimeSwap) (G ∘ torusSpaceTimeSwap)
    (periodic_weak_derivative_swap T Lx Ly r G _ hr)
    (hr₂.comp_measurePreserving hm) (hG₂.comp_measurePreserving hm)
  have he := periodic_weak_derivative_swap T Ly Lx _ _ (0,1) hf
  simpa only [Function.comp_apply,torusSpaceTimeSwap_involutive,Prod.swap] using he

/-- The nonnegative density in the entropy class has the original weak
gradients (2\sqrt p\,G_i). Its square-root gradients vanish on the
zero set, so both versions of the relative score agree there as well. -/
theorem periodic_entropy_density_gradients {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (p Gx Gy : ℝ × (ℝ × ℝ) → ℝ)
    (hp : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w)
    (hX : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => Real.sqrt (p w)) Gx (1,0))
    (hY : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => Real.sqrt (p w)) Gy (0,1))
    (hr : MemLp (fun w => Real.sqrt (p w)) 2 (activeRectMeasure T Lx Ly))
    (hx₂ : MemLp Gx 2 (activeRectMeasure T Lx Ly))
    (hy₂ : MemLp Gy 2 (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly p (fun w => 2*Real.sqrt (p w)*Gx w) (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly p (fun w => 2*Real.sqrt (p w)*Gy w) (0,1) ∧
      ∀ᵐ w ∂activeRectMeasure T Lx Ly, p w=0 → Gx w=0 ∧ Gy w=0 := by
  let r := fun w => Real.sqrt (p w)
  have he : (fun w => (r w)^2) =ᵐ[activeRectMeasure T Lx Ly] p :=
    hp.mono (fun w hw => Real.sq_sqrt hw)
  have hchange (G : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ)
      (H : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => (r w)^2) G v) :
      HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G v := by
    refine ⟨H.1.congr he,H.2.1,?_⟩
    intro φ
    rw [H.2.2 φ]
    apply congrArg Neg.neg
    apply integral_congr_ae
    exact he.mono (fun w hw => congrArg (fun u => u*periodicTimeTestDerivative Lx Ly v φ w) hw)
  refine ⟨hchange _ _ (periodic_price_weak_square hx hy r Gx hX hr hx₂),
    hchange _ _ (periodic_factor_weak_square hx hy r Gy hY hr hy₂),?_⟩
  have hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ r w := ae_of_all _ (fun w => Real.sqrt_nonneg (p w))
  filter_upwards [periodic_price_weak_derivative_zero_set hx hy r Gx hX hn,
    periodic_factor_weak_derivative_zero_set hx hy r Gy hY hn] with w h₁ h₂
  intro hw
  have hw' : r w=0 := by simp [r,hw]
  exact ⟨h₁ hw',h₂ hw'⟩

/-- The derivative of the weak density divided by the positive classical
density pairs with the classical current through integration by parts.
This is the term involving the comparator's equation in (15.30). -/
theorem weak_periodic_relative_quotient_pairing {L : ℝ} (hL : 0 < L)
    (p D q J : ℝ → ℝ) (hp : HasPeriodicIntervalWeakDerivative L p D)
    (cq : ContDiff ℝ 1 q) (hq : ∀ x ∈ Icc 0 L, 0 < q x) (qper : q L=q 0)
    (cJ : ContDiff ℝ 1 J) (Jper : J L=J 0) :
    (∫ x in Icc 0 L, (p x/q x)*deriv J x) =
      -(∫ x in Icc 0 L, ((D x*q x-p x*deriv q x)/(q x)^2)*J x) := by
  have hqc : HasPeriodicIntervalWeakDerivative L q (deriv q) :=
    periodic_interval_weak_of_ac L hL q _ q Filter.EventuallyEq.rfl
      cq.contDiffOn.absolutelyContinuousOnInterval qper
      (ae_of_all _ (fun x => (cq.differentiable (by norm_num) x).hasDerivAt))
  obtain ⟨x,hx,hxmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hL.le) cq.continuous.continuousOn
  have hb : ∀ᵐ y ∂volume.restrict (Icc 0 L), q x ≤ q y :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy => hxmin hy)
  exact (hp.div hqc hL (q x) (hq x hx) hb).pair_ac hL J
    cJ.contDiffOn.absolutelyContinuousOnInterval Jper

/-- The factor part of the classical forward equation pairs with the
quotient by its weak derivative on the original space-time cylinder. -/
theorem weak_periodic_factor_relative_quotient_pairing {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (u D p J : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ)
    (hu : HasPeriodicSpaceTimeWeakDerivative T Lx Ly u D (0,1))
    (cp : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun z => p (t,z)))
    (pp : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => p (t,z)) Lx Ly)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, 0 < p (t,z))
    (cJ : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun z => J (t,z)))
    (pJ : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => J (t,z)) Lx Ly)
    (hi : Integrable (fun w => β w.1*(u w/p w)*partialY (fun z => J (w.1,z)) w.2)
      (activeRectMeasure T Lx Ly))
    (hj : Integrable (fun w => β w.1*((D w*p w-u w*partialY (fun z => p (w.1,z)) w.2)/(p w)^2)*J w)
      (activeRectMeasure T Lx Ly)) :
    (∫ w, β w.1*(u w/p w)*partialY (fun z => J (w.1,z)) w.2 ∂activeRectMeasure T Lx Ly) =
      -(∫ w, β w.1*((D w*p w-u w*partialY (fun z => p (w.1,z)) w.2)/(p w)^2)*J w
        ∂activeRectMeasure T Lx Ly) := by
  let A := fun w : ℝ × (ℝ × ℝ) => β w.1*(u w/p w)*partialY (fun z => J (w.1,z)) w.2
  let B := fun w : ℝ × (ℝ × ℝ) =>
    β w.1*((D w*p w-u w*partialY (fun z => p (w.1,z)) w.2)/(p w)^2)*J w
  let e := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hi' : Integrable (fun w : (ℝ × ℝ) × ℝ => A (w.1.1,(w.1.2,w.2))) (activeJointMeasure T Lx Ly) :=
    e.integrable_comp_of_integrable hi
  have hj' : Integrable (fun w : (ℝ × ℝ) × ℝ => B (w.1.1,(w.1.2,w.2))) (activeJointMeasure T Lx Ly) :=
    e.integrable_comp_of_integrable hj
  have hA := e.integral_comp' A
  have hB := e.integral_comp' B
  change (∫ w : (ℝ × ℝ) × ℝ, A (w.1.1,(w.1.2,w.2)) ∂activeJointMeasure T Lx Ly) =
    ∫ w, A w ∂activeRectMeasure T Lx Ly at hA
  change (∫ w : (ℝ × ℝ) × ℝ, B (w.1.1,(w.1.2,w.2)) ∂activeJointMeasure T Lx Ly) =
    ∫ w, B w ∂activeRectMeasure T Lx Ly at hB
  change (∫ w, A w ∂activeRectMeasure T Lx Ly) = -(∫ w, B w ∂activeRectMeasure T Lx Ly)
  rw [← hA,← hB,activeJointMeasure,integral_prod _ hi',integral_prod _ hj',← integral_neg]
  apply integral_congr_ae
  have ht : ∀ᵐ tx ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun t ht => Ioc_subset_Icc_self ht))
  filter_upwards [periodic_factor_full_weak_fibres T Lx Ly hx hy u D hu,ht] with tx htx htt
  let f := fun y => p (tx.1,(tx.2,y))
  let C := fun y => J (tx.1,(tx.2,y))
  have fy : ContDiff ℝ 1 f := (cp tx.1 htt).comp ((contDiff_const (c := tx.2)).prodMk contDiff_id)
  have cy : ContDiff ℝ 1 C := (cJ tx.1 htt).comp ((contDiff_const (c := tx.2)).prodMk contDiff_id)
  have pf : f Ly=f 0 := by simpa only [zero_add] using (pp tx.1 htt).2 tx.2 0
  have pC : C Ly=C 0 := by simpa only [zero_add] using (pJ tx.1 htt).2 tx.2 0
  have df : deriv f=fun y => partialY (fun z => p (tx.1,z)) (tx.2,y) :=
    funext (fun y => (hasDerivAt_partialY_slice_of_contDiff_one _ (cp tx.1 htt) tx.2 y).deriv)
  have dC : deriv C=fun y => partialY (fun z => J (tx.1,z)) (tx.2,y) :=
    funext (fun y => (hasDerivAt_partialY_slice_of_contDiff_one _ (cJ tx.1 htt) tx.2 y).deriv)
  have he := weak_periodic_relative_quotient_pairing hy _ _ f C htx fy
    (fun y _ => hp tx.1 htt (tx.2,y)) pf cy pC
  rw [df,dC] at he
  change (∫ y in Icc 0 Ly, A (tx.1,(tx.2,y))) = -(∫ y in Icc 0 Ly, B (tx.1,(tx.2,y)))
  dsimp only [A,B]
  simp_rw [mul_assoc]
  rw [integral_const_mul,integral_const_mul,he,mul_neg]

/-- The factor calculation transports to the price coordinate by the
measure-preserving swap of the two spatial circles. -/
theorem weak_periodic_price_relative_quotient_pairing {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (u D p J : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ)
    (hu : HasPeriodicSpaceTimeWeakDerivative T Lx Ly u D (1,0))
    (cp : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun z => p (t,z)))
    (pp : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => p (t,z)) Lx Ly)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, 0 < p (t,z))
    (cJ : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun z => J (t,z)))
    (pJ : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => J (t,z)) Lx Ly)
    (hi : Integrable (fun w => β w.1*(u w/p w)*partialX (fun z => J (w.1,z)) w.2)
      (activeRectMeasure T Lx Ly))
    (hj : Integrable (fun w => β w.1*((D w*p w-u w*partialX (fun z => p (w.1,z)) w.2)/(p w)^2)*J w)
      (activeRectMeasure T Lx Ly)) :
    (∫ w, β w.1*(u w/p w)*partialX (fun z => J (w.1,z)) w.2 ∂activeRectMeasure T Lx Ly) =
      -(∫ w, β w.1*((D w*p w-u w*partialX (fun z => p (w.1,z)) w.2)/(p w)^2)*J w
        ∂activeRectMeasure T Lx Ly) := by
  let A := fun w : ℝ × (ℝ × ℝ) => β w.1*(u w/p w)*partialX (fun z => J (w.1,z)) w.2
  let B := fun w : ℝ × (ℝ × ℝ) =>
    β w.1*((D w*p w-u w*partialX (fun z => p (w.1,z)) w.2)/(p w)^2)*J w
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
  have hm := torusSpaceTimeSwap_measurePreserving T Ly Lx
  have hh (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (z : ℝ × ℝ) :
      partialY (fun w => f w.swap) z = partialX f z.swap :=
    (hasDerivAt_partialY_slice_of_contDiff_one _ (hf.comp (contDiff_snd.prodMk contDiff_fst)) z.1 z.2).unique
      (hasDerivAt_partialX_slice_of_contDiff_one f hf z.2 z.1)
  have ht : ∀ᵐ w ∂activeRectMeasure T Ly Lx, w.1 ∈ Icc 0 T :=
    (active_rect_ae_cylinder T Ly Lx).mono (fun _ hw => hw.1)
  let A' := fun w : ℝ × (ℝ × ℝ) => β w.1*((u ∘ torusSpaceTimeSwap) w/(p ∘ torusSpaceTimeSwap) w)*
    partialY (fun z => (J ∘ torusSpaceTimeSwap) (w.1,z)) w.2
  let B' := fun w : ℝ × (ℝ × ℝ) =>
    β w.1*(((D ∘ torusSpaceTimeSwap) w*(p ∘ torusSpaceTimeSwap) w-
      (u ∘ torusSpaceTimeSwap) w*partialY (fun z => (p ∘ torusSpaceTimeSwap) (w.1,z)) w.2)/
      ((p ∘ torusSpaceTimeSwap) w)^2)*(J ∘ torusSpaceTimeSwap) w
  have ea : A ∘ torusSpaceTimeSwap =ᵐ[activeRectMeasure T Ly Lx] A' := ht.mono (fun w hw => by
    have hc := hh (fun z => J (w.1,z)) (cJ w.1 hw) w.2
    exact congrArg (fun v => β w.1*(u (torusSpaceTimeSwap w)/p (torusSpaceTimeSwap w))*v) hc.symm)
  have eb : B ∘ torusSpaceTimeSwap =ᵐ[activeRectMeasure T Ly Lx] B' := ht.mono (fun w hw => by
    have hc := hh (fun z => p (w.1,z)) (cp w.1 hw) w.2
    exact congrArg (fun v => β w.1*((D (torusSpaceTimeSwap w)*p (torusSpaceTimeSwap w)-
      u (torusSpaceTimeSwap w)*v)/(p (torusSpaceTimeSwap w))^2)*J (torusSpaceTimeSwap w)) hc.symm)
  have he := weak_periodic_factor_relative_quotient_pairing hy hx (u ∘ torusSpaceTimeSwap)
    (D ∘ torusSpaceTimeSwap) (p ∘ torusSpaceTimeSwap) (J ∘ torusSpaceTimeSwap) β
    (periodic_weak_derivative_swap T Lx Ly u D _ hu)
    (fun t ht' => (cp t ht').comp (contDiff_snd.prodMk contDiff_fst))
    (fun t ht' => ⟨(pp t ht').2,(pp t ht').1⟩) (fun t ht' z => hp t ht' z.swap)
    (fun t ht' => (cJ t ht').comp (contDiff_snd.prodMk contDiff_fst))
    (fun t ht' => ⟨(pJ t ht').2,(pJ t ht').1⟩)
    ((hm.integrable_comp_of_integrable hi).congr ea) ((hm.integrable_comp_of_integrable hj).congr eb)
  change (∫ w, A' w ∂activeRectMeasure T Ly Lx) = -(∫ w, B' w ∂activeRectMeasure T Ly Lx) at he
  rw [← integral_congr_ae ea,← integral_congr_ae eb] at he
  have ha := hm.integral_comp e.measurableEmbedding A
  have hb := hm.integral_comp e.measurableEmbedding B
  exact ha.symm.trans (he.trans (congrArg Neg.neg hb))

end LSV
