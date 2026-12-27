/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicScalarFluxPrimitive
import LSV.StrongExistence.Proposition157Scalar

/-! Scalar distributional uniqueness on the price circle for (L^2)
densities with their prescribed initial trace. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology InnerProductSpace

noncomputable section

namespace LSV

/-- Borel representatives agreeing on the cell give the same weak
first-order inverse there. -/
theorem periodicFirstOrderValue_congr {L : ℝ} (hL : 0 ≤ L)
    {f g : ℝ → ℝ} (he : f =ᵐ[volume.restrict (Icc 0 L)] g) {x : ℝ} (hx : x ∈ Icc 0 L) :
    periodicFirstOrderValue L f x=periodicFirstOrderValue L g x := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 L) :
      (∫ y in 0..t, Real.exp y*(2*f y))=∫ y in 0..t, Real.exp y*(2*g y) := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right ht.2)) he] with y hy
    rw [hy]
  unfold periodicFirstOrderValue
  dsimp only
  rw [hh L ⟨hL,le_rfl⟩,hh x hx]

/-- Joint (L^2) control of the inverse passes to almost-everywhere
representatives on the same product measure. -/
theorem periodicFirstOrderValue_memLp_two_ae {T L : ℝ} (hL : 0 < L)
    (r : ℝ × ℝ → ℝ) (hr : MemLp r 2 (activePriceMeasure T L)) :
    MemLp (fun tx : ℝ × ℝ => periodicFirstOrderValue L (fun x => r (tx.1,x)) tx.2) 2
      (activePriceMeasure T L) := by
  let μ := activeTimeMeasure T
  let ν := (volume : Measure ℝ).restrict (Icc 0 L)
  let r' := hr.aemeasurable.mk r
  have he : r =ᵐ[μ.prod ν] r' := hr.aemeasurable.ae_eq_mk
  have hi := periodicFirstOrderValue_memLp_two μ hL r' hr.aemeasurable.measurable_mk (hr.ae_eq he)
  apply hi.ae_eq
  have h₁ : ∀ᵐ tx : ℝ × ℝ ∂μ.prod ν, ∀ᵐ y ∂ν, r (tx.1,y)=r' (tx.1,y) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod he)
  have h₂ : ∀ᵐ tx : ℝ × ℝ ∂μ.prod ν, tx.2 ∈ Icc 0 L :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h₁,h₂] with tx hr hx
  have eh : (fun y => r (tx.1,y)) =ᵐ[ν] (fun y => r' (tx.1,y)) := hr
  exact periodicFirstOrderValue_congr hL.le eh.symm hx

/-- Lift the scalar inverse evolution to the rectangle used by the
periodic Hilbert-space energy identity. -/
theorem TestsScalarFluxWithInitial.first_order_rectangle {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    (r F : ℝ × ℝ → ℝ) (hr : Integrable r (activePriceMeasure T L))
    (hF : Integrable F (activePriceMeasure T L))
    (hw : TestsScalarFluxWithInitial T L r F 0) :
    let w := fun tx : ℝ × ℝ => periodicFirstOrderValue L (fun x => r (tx.1,x)) tx.2
    TestsRealDivergence T L 1 (liftScalar w) (liftScalar (fun tx => 2*F tx)) 0 := by
  intro w ψ hψ hper
  let f := marginal 1 ψ
  have hf := smooth_marginal 1 ψ hψ
  have hp := periodic_marginal ψ L 1 hper.1
  obtain ⟨hm,hz,he,h⟩ := hw.first_order_evolution hT hL r F hr hF f hf hp
  refine ⟨_,hm,hz,?_,?_⟩
  · filter_upwards [he,hr.prod_right_ae] with t ht it
    have iw := (periodicFirstOrderValue_weak hL _ it).1
    exact ht.trans (lifted_scalar_pair _ _ _ iw hψ.continuous).symm
  · intro β hs
    refine (h β hs).trans (integral_congr_ae ?_)
    have hd : deriv f=marginal 1 (partialX ψ) := funext (fun x => (marginal_derivative 1 ψ hψ x).deriv)
    filter_upwards [hF.prod_right_ae] with t ht
    have hh := lifted_scalar_pair L (fun x => 2*F (t,x)) (partialX ψ) (ht.const_mul _)
      (smooth_partialX _ hψ).continuous
    rw [← hd] at hh
    change -(∫ x in Icc 0 L, F (t,x)*deriv f x)*β t=
      (-(physicalPair L 1 (fun z => 2*F (t,z.1)) (partialX ψ)+
        physicalPair L 1 0 (partialY ψ))/2)*β t
    rw [hh]
    have hz : physicalPair L 1 0 (partialY ψ)=0 := by simp [physicalPair]
    rw [hz,add_zero]
    have h₁ : (∫ x in Icc 0 L, 2*F (t,x)*deriv f x) =
        2*(∫ x in Icc 0 L, F (t,x)*deriv f x) := by
      simp_rw [mul_assoc,integral_const_mul]
    rw [h₁]
    ring

set_option maxHeartbeats 1300000 in
/-- Two scalar distributional solutions with the same initial datum have
zero density difference under uniform ellipticity. The only density
bound used here is joint (L^2). -/
theorem TestsScalarFluxWithInitial.zero_difference {T L A B : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hA : 0 < A)
    (r F a : ℝ × ℝ → ℝ)
    (hr : MemLp r 2 (activePriceMeasure T L)) (hF : MemLp F 2 (activePriceMeasure T L))
    (ha : ∀ᵐ tx ∂activePriceMeasure T L, a tx ∈ Icc A B ∧ F tx=a tx*r tx)
    (hw : TestsScalarFluxWithInitial T L r F 0) :
    r =ᵐ[activePriceMeasure T L] 0 := by
  let w := fun tx : ℝ × ℝ => periodicFirstOrderValue L (fun x => r (tx.1,x)) tx.2
  let d := fun tx : ℝ × ℝ => 2*r tx-w tx
  let j := fun tx : ℝ × ℝ => 2*F tx
  let ν := rectangleMeasure L 1
  let μ := activeTimeMeasure T
  have ir := hr.integrable (by norm_num)
  have iF := hF.integrable (by norm_num)
  have mW : MemLp w 2 (activePriceMeasure T L) := periodicFirstOrderValue_memLp_two_ae hL r hr
  have mD : MemLp d 2 (activePriceMeasure T L) := (hr.const_mul 2).sub mW
  have mJ : MemLp j 2 (activePriceMeasure T L) := hF.const_mul 2
  obtain ⟨U,_,rU⟩ := exists_rectangle_representative hL zero_lt_one _ (liftScalar_memLp _ mW)
  obtain ⟨X,iX,rX⟩ := exists_rectangle_representative hL zero_lt_one _ (liftScalar_memLp _ mD)
  obtain ⟨J,iJ,rJ⟩ := exists_rectangle_representative hL zero_lt_one _ (liftScalar_memLp _ mJ)
  have rzero : ∀ᵐ z ∂ν, (0 : RectangleState L 1) z = (0 : ℂ) := by
    have hc : ENNReal.ofReal L⁻¹ * ENNReal.ofReal (1:ℝ)⁻¹ ≠ 0 := by positivity
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact Lp.coeFn_zero ℂ 2 _
  have rz : RepresentsRectangle (T := T) (0 : ℝ → RectangleState L 1) 0 :=
    ae_of_all _ (fun t => rzero)
  have gX : ∀ᵐ t ∂μ, ∀ᵐ _ ∂volume.restrict (Icc (0:ℝ) 1),
      HasPeriodicIntervalWeakDerivative L (fun x => w (t,x)) (fun x => d (t,x)) :=
    ir.prod_right_ae.mono (fun t ht => ae_of_all _ (fun _ => periodicFirstOrderValue_weak hL _ ht))
  have gY : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict (Icc 0 L),
      HasPeriodicIntervalWeakDerivative 1 (fun _ => w (t,x)) (fun _ => 0) :=
    ae_of_all _ (fun t => ae_of_all _ (fun x =>
      periodic_interval_weak_of_smooth 1 zero_lt_one _ _ contDiff_const (fun y => hasDerivAt_const y _) rfl))
  have hgrad := sliced_gradients_to_rectangle hL zero_lt_one U X 0 (liftScalar w) (liftScalar d) 0
    rU rX rz gX gY ((liftScalar_memLp _ mW).integrable (by norm_num))
      ((liftScalar_memLp _ mD).integrable (by norm_num)) (integrable_zero _ _ _)
  have heq := real_divergence_to_rectangle hL zero_lt_one U J 0 _ _ 0 rU rJ rz
    (hw.first_order_rectangle hT hL r F ir iF)
    ((liftScalar_memLp _ mJ).integrable (by norm_num)) (integrable_zero _ _ _)
  obtain ⟨hac,h0,hE,hder⟩ := rectangle_divergence_energy hT hL zero_lt_one U X 0 J 0 iX MemLp.zero
    iJ MemLp.zero hgrad heq
  let E := fun t => ∫ s in 0..t, -((⟪X s,J s⟫_ℂ).re+
    (⟪(0 : ℝ → RectangleState L 1) s,(0 : ℝ → RectangleState L 1) s⟫_ℂ).re)
  change AbsolutelyContinuousOnInterval E 0 T at hac
  change E 0 = 0 at h0
  have ir₂ := (liftScalar_memLp r hr).integrable_sq.prod_right_ae
  have hineq : ∀ᵐ t ∂μ, deriv E t ≤ B/2*E t -
      (2*A/L)*(∫ z, (r (t,z.1))^2 ∂ν) := by
    filter_upwards [hder,hE,rU,rX,rJ,ir₂,Measure.ae_ae_of_ae_prod ha] with t hd he ru rx rj iR hA'
    have iR : Integrable (fun z : ℝ × ℝ => (r (t,z.1))^2) ν := iR
    have ip := rectangle_real_inner hL zero_lt_one (X t) (J t) _ _ rx rj
    have ie := rectangle_real_inner hL zero_lt_one (U t) (U t) _ _ ru ru
    change deriv E t = _ at hd
    change ‖U t‖^2 = E t at he
    rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner (𝕜 := ℂ)] at ie
    rw [hd,← he,ip.2,ie.2]
    simp only [Pi.zero_apply,inner_zero_left,Complex.zero_re,add_zero,inv_one,mul_one]
    rw [← mul_neg,← integral_neg]
    have hR : 2*A/L = L⁻¹*(2*A) := by ring
    rw [hR,mul_left_comm (B/2),mul_assoc L⁻¹ (2*A),← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (ie.1.const_mul _) (iR.const_mul _)]
    apply integral_mono_ae ip.1.neg ((ie.1.const_mul _).sub (iR.const_mul _))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA'] with z hz
    change -((2*r (t,z.1)-w (t,z.1))*(2*F (t,z.1))) ≤
      B/2*(w (t,z.1)*w (t,z.1))-2*A*(r (t,z.1))^2
    rw [hz.2]
    have hpos := hA.le.trans hz.1.1
    nlinarith only [mul_nonneg hpos (sq_nonneg (2*r (t,z.1)-w (t,z.1))),
      mul_nonneg (sub_nonneg.mpr hz.1.1) (sq_nonneg (r (t,z.1))),
      mul_nonneg (sub_nonneg.mpr hz.1.2) (sq_nonneg (w (t,z.1)))]
  have hn : ∀ t ∈ Icc 0 T, 0 ≤ E t := by
    apply continuous_interval_nonnegative_of_ae E T hT
      (by simpa only [uIcc_of_le hT.le] using hac.continuousOn)
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hE] with t he
    change ‖U t‖^2 = E t at he
    rw [← he]
    exact sq_nonneg _
  have hdiff : ∀ᵐ t ∂μ, deriv E t ≤ B/2*E t :=
    hineq.mono (fun t ht => ht.trans (sub_le_self _ (mul_nonneg (by positivity)
      (integral_nonneg (fun _ => sq_nonneg _)))))
  have hz := energy_zero_of_differential_bound hT.le E (fun _ => B/2) hac intervalIntegrable_const h0 hn hdiff
  have hdom : ∀ᵐ t ∂μ, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict (Icc 0 L), r (t,x)=0 := by
    filter_upwards [hineq,hdom,ir₂] with t ht ht' iR
    have iR : Integrable (fun z : ℝ × ℝ => (r (t,z.1))^2) ν := iR
    have hloc : E =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact hz s (Ioo_subset_Icc_self hs)
    have hd : deriv E t=0 := by rw [hloc.deriv_eq,deriv_const]
    rw [hd,hz t (Ioo_subset_Icc_self ht'),mul_zero,zero_sub] at ht
    have hn' : 0 ≤ ∫ z : ℝ × ℝ, (r (t,z.1))^2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
    have hzero : (∫ z : ℝ × ℝ, (r (t,z.1))^2 ∂ν)=0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp ht) (by positivity)) hn'
    have hR := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun z : ℝ × ℝ => sq_nonneg (r (t,z.1)))) iR).mp hzero
    have hs := Measure.ae_ae_of_ae_prod hR
    filter_upwards [hs] with x hx
    have hmass : (volume.restrict (Icc (0:ℝ) 1)).real univ = 1 := by
      simp [Measure.real,Measure.restrict_apply,Real.volume_Icc]
    have hν : (ae (volume.restrict (Icc (0:ℝ) 1))).NeBot := ae_neBot.mpr (fun he => by simp [he] at hmass)
    obtain ⟨y,hy⟩ := hx.exists
    change (r (t,x))^2=0 at hy
    exact mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
  exact ae_eq_prod_of_ae_fibres _ _ hr.aemeasurable aemeasurable_const hae

/-- Two tested scalar solutions with the same initial marginal agree
for the same bounded elliptic price coefficient. -/
theorem TestsScalarFluxWithInitial.eq_of_initial_eq {T L A B : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hA : 0 < A)
    (a r q : ℝ × ℝ → ℝ) (r₀ q₀ : ℝ → ℝ)
    (hr : MemLp r 2 (activePriceMeasure T L)) (hq : MemLp q 2 (activePriceMeasure T L))
    (hma : AEStronglyMeasurable a (activePriceMeasure T L))
    (ha : ∀ᵐ tx ∂activePriceMeasure T L, a tx ∈ Icc A B)
    (h₀ : r₀ =ᵐ[volume.restrict (Icc 0 L)] q₀)
    (wr : TestsScalarFluxWithInitial T L r (a*r) r₀)
    (wq : TestsScalarFluxWithInitial T L q (a*q) q₀) :
    r =ᵐ[activePriceMeasure T L] q := by
  let μ := activeTimeMeasure T
  have mua : MemLp a ∞ (activePriceMeasure T L) :=
    memLp_top_of_bound hma B (ha.mono (fun _ hx => (Real.norm_of_nonneg (hA.le.trans hx.1)).le.trans hx.2))
  have hR : MemLp (a*r) 2 (activePriceMeasure T L) := mua.mul hr
  have hQ : MemLp (a*q) 2 (activePriceMeasure T L) := mua.mul hq
  have w : TestsScalarFluxWithInitial T L (r-q) (a*r-a*q) 0 := by
    intro ψ hψ hper β hs
    let ψ₂ := fun x => deriv (deriv ψ) x-deriv ψ x
    have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
    have hc₂ : Continuous ψ₂ := (hψ'.continuous_deriv (by simp)).sub hψ'.continuous
    have iR := integrable_scalar_cell_mul r ψ (hr.integrable (by norm_num)) hψ.continuous
    have iQ := integrable_scalar_cell_mul q ψ (hq.integrable (by norm_num)) hψ.continuous
    have jR := integrable_scalar_cell_mul (a*r) ψ₂ (hR.integrable (by norm_num)) hc₂
    have jQ := integrable_scalar_cell_mul (a*q) ψ₂ (hQ.integrable (by norm_num)) hc₂
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 T) (β.property.1.continuous_deriv (by simp)).continuousOn
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 T) β.property.1.continuous.continuousOn
    have ht : ∀ᵐ t ∂μ, t ∈ Icc 0 T :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
    have hsub (f g : ℝ × ℝ → ℝ) (χ u : ℝ → ℝ) (cu : Continuous u) (K : ℝ)
        (hK : ∀ t ∈ Icc 0 T, ‖u t‖≤K)
        (if₁ : Integrable (fun tx => f tx*χ tx.2) (activePriceMeasure T L))
        (ig₁ : Integrable (fun tx => g tx*χ tx.2) (activePriceMeasure T L)) :
        (∫ t, u t*(∫ x in Icc 0 L, (f-g) (t,x)*χ x) ∂μ) =
          (∫ t, u t*(∫ x in Icc 0 L, f (t,x)*χ x) ∂μ)-
          (∫ t, u t*(∫ x in Icc 0 L, g (t,x)*χ x) ∂μ) := by
      rw [← integral_sub (if₁.integral_prod_left.bdd_mul cu.aestronglyMeasurable (ht.mono hK))
        (ig₁.integral_prod_left.bdd_mul cu.aestronglyMeasurable (ht.mono hK))]
      apply integral_congr_ae
      filter_upwards [if₁.prod_right_ae,ig₁.prod_right_ae] with t hf hg
      simp only [Pi.sub_apply,sub_mul,integral_sub hf hg,mul_sub]
    have e₁ := hsub r q ψ (deriv (β : ℝ → ℝ)) (β.property.1.continuous_deriv (by simp)) C hC iR iQ
    have e₂ := hsub (a*r) (a*q) ψ₂ (fun t => β t/2) (β.property.1.continuous.div_const 2) (D/2)
      (fun t ht => by rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
                      exact div_le_div_of_nonneg_right (hD t ht) (by norm_num)) jR jQ
    have hwr := wr ψ hψ hper β hs
    have hwq := wq ψ hψ hper β hs
    have hinit : (∫ x in Icc 0 L, r₀ x*ψ x)=∫ x in Icc 0 L, q₀ x*ψ x :=
      integral_congr_ae (h₀.mono (fun x hx => congrArg (·*ψ x) hx))
    simp_rw [mul_div_right_comm] at hwr hwq ⊢
    change (∫ t, deriv (β : ℝ → ℝ) t*(∫ x in Icc 0 L, (r-q) (t,x)*ψ x) ∂μ) +
      (∫ t, β t/2*(∫ x in Icc 0 L, (a*r-a*q) (t,x)*ψ₂ x) ∂μ)+_ = 0
    rw [e₁,e₂]
    simp only [Pi.zero_apply,zero_mul,integral_zero,mul_zero,add_zero]
    rw [hinit] at hwr
    linarith
  have he := w.zero_difference hT hL hA (r-q) (a*r-a*q) a (hr.sub hq) (hR.sub hQ)
    (ha.mono (fun tx hx => ⟨hx,by simp only [Pi.sub_apply,Pi.mul_apply,mul_sub]⟩))
  exact he.mono (fun tx hx => sub_eq_zero.mp hx)

end LSV
