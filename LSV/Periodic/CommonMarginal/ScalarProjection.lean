/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Assembly
import LSV.ScalarConstructedTimeDerivative

/-! Identification of arbitrary projected marginals with the periodic solution of Lemma 13.4. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

def TestsScalarForward (T L : ℝ) (a q : ℝ × ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Function.Periodic ψ L → ∀ β : scalarCompactTests,
    tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
    (∫ t, deriv (β : ℝ → ℝ) t*(∫ x in Icc 0 L, q (t,x)*ψ x) +
      β t/2*(∫ x in Icc 0 L, q (t,x)*(a (t,x)*(deriv (deriv ψ) x-deriv ψ x)))
      ∂activeTimeMeasure T) = 0

private theorem scalar_separated_integrable {T L : ℝ}
    (f : ℝ × ℝ → ℝ) (hf : Integrable f (activePriceMeasure T L))
    (ψ : ℝ × ℝ → ℝ) (hψ : Continuous ψ) :
    Integrable (fun z => f z*ψ z) (activePriceMeasure T L) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 T ×ˢ Icc 0 L) hψ.continuousOn
  have ht : ∀ᵐ w ∂activePriceMeasure T L, w.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hx : ∀ᵐ w ∂activePriceMeasure T L, w.2 ∈ Icc 0 L :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  exact hf.mul_bdd hψ.aestronglyMeasurable ((ht.and hx).mono (fun z h => hB z ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩))

theorem classical_scalar_forward (d : SmoothPeriodicScalarInput) :
    TestsScalarForward d.T d.L d.a (d.classicalDensity.jet 0) := by
  intro ψ hψ hper β hβ
  let f := fun w : ℝ × ℝ => β w.1 * ψ w.2
  have hf : ContDiff ℝ ∞ f := (β.property.1.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  let F : scalarPeriodicTests d.L := ⟨f,hf,fun t x => congrArg (β t * ·) (hper x)⟩
  have βzero (t : ℝ) (ht : t ∉ Ioo 0 d.T) : β t = 0 :=
    Function.notMem_support.mp (fun he => ht (hβ (subset_tsupport _ he)))
  have he := d.weakDensity_full_time_test_equation F
    (fun x => by change β 0 * ψ x = 0; rw [βzero 0 (by simp),zero_mul])
    (fun x => by change β d.T * ψ x = 0; rw [βzero _ (by simp),zero_mul])
  have eX (z : ℝ × ℝ) : partialX f z = deriv (β : ℝ → ℝ) z.1 * ψ z.2 :=
    (smooth_slice_derivative_x _ hf z.1 z.2).unique
      ((β.property.1.differentiable (by simp) z.1).hasDerivAt.mul_const (ψ z.2))
  have eY (z : ℝ × ℝ) : partialY f z = β z.1*deriv ψ z.2 :=
    (smooth_slice_derivative_y _ hf z.1 z.2).unique
      ((hψ.differentiable (by simp) z.2).hasDerivAt.const_mul (β z.1))
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have eYY (z : ℝ × ℝ) : partialY (partialY f) z = β z.1*deriv (deriv ψ) z.2 := by
    rw [funext eY]
    exact (smooth_slice_derivative_y _ ((β.property.1.comp contDiff_fst).mul
      (hψ'.comp contDiff_snd)) z.1 z.2).unique ((hψ'.differentiable (by simp) z.2).hasDerivAt.const_mul (β z.1))
  have ea := d.classicalDensity.occupation
  rw [d.scalarOccupationBase_eq_active] at ea
  have ha := d.smooth_a.continuous
  let D := fun z : ℝ × ℝ => deriv (β : ℝ → ℝ) z.1*ψ z.2
  let G := fun z : ℝ × ℝ => β z.1/2*(d.a z*(deriv (deriv ψ) z.2-deriv ψ z.2))
  have hd : Continuous D := ((β.property.1.continuous_deriv (by simp)).comp continuous_fst).mul
    (hψ.continuous.comp continuous_snd)
  have hg : Continuous G := ((β.property.1.continuous.comp continuous_fst).div_const 2).mul
    (ha.mul (((hψ'.continuous_deriv (by simp)).sub hψ'.continuous).comp continuous_snd))
  have hq : Integrable (d.classicalDensity.jet 0) (activePriceMeasure d.T d.L) := by
    rw [← d.scalarOccupationBase_eq_active]
    exact (d.weakDensity_integrable.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr
      d.classicalDensity.occupation.symm
  have id' := scalar_separated_integrable _ hq D hd
  have ig := scalar_separated_integrable _ hq G hg
  have e₁ : (∫ z, d.classicalDensity.jet 0 z*D z ∂activePriceMeasure d.T d.L) =
      ∫ z, d.weakDensity z*partialX (F : ℝ × ℝ → ℝ) z ∂activePriceMeasure d.T d.L := by
    apply integral_congr_ae
    filter_upwards [ea] with z hz
    change _ = _ * partialX f z
    rw [eX,hz]
  have e₂ : (∫ z, d.classicalDensity.jet 0 z*G z ∂activePriceMeasure d.T d.L) =
      ∫ z, (d.a z*d.weakDensity z)*scalarForwardTest F z ∂activePriceMeasure d.T d.L := by
    apply integral_congr_ae
    filter_upwards [ea] with z hz
    change _ = _ * ((partialY (partialY f) z-partialY f z)/2)
    rw [hz,eYY,eY]
    dsimp [G]; ring
  rw [← e₁,← e₂,activePriceMeasure,integral_prod _ id',integral_prod _ ig,← integral_add
    id'.integral_prod_left ig.integral_prod_left] at he
  apply Eq.trans _ he
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    have eD (x : ℝ) : d.classicalDensity.jet 0 (t,x)*D (t,x) =
        deriv (β : ℝ → ℝ) t * (d.classicalDensity.jet 0 (t,x) * ψ x) := by dsimp [D]; ring
    have eG (x : ℝ) : d.classicalDensity.jet 0 (t,x)*G (t,x) =
        β t/2 * (d.classicalDensity.jet 0 (t,x)*(d.a (t,x)*(deriv (deriv ψ) x-deriv ψ x))) := by
      dsimp [G]; ring
    simp_rw [eD,eG,integral_const_mul])

def liftScalar (u : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) := u (w.1,w.2.1)

theorem liftScalar_memLp {T L : ℝ} (u : ℝ × ℝ → ℝ)
    (hu : MemLp u 2 (activePriceMeasure T L)) :
    MemLp (liftScalar u) 2 (activeRectMeasure T L 1) :=
  (hu.comp_fst (volume.restrict (Icc (0:ℝ) 1))).comp_measurePreserving
    (measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 L))
      (volume.restrict (Icc (0:ℝ) 1))).symm

theorem lifted_scalar_pair (L : ℝ) (u : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ)
    (hu : IntegrableOn u (Icc 0 L)) (hp : Continuous ψ) :
    physicalPair L 1 (fun z => u z.1) ψ = ∫ x in Icc 0 L, u x*marginal 1 ψ x := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 L ×ˢ Icc (0:ℝ) 1) hp.continuousOn
  have hi : Integrable (fun z : ℝ × ℝ => u z.1) (rectangleMeasure L 1) :=
    ((memLp_one_iff_integrable.mpr hu).comp_fst (volume.restrict (Icc (0:ℝ) 1))).integrable le_rfl
  have h := hi.mul_bdd hp.aestronglyMeasurable ((rectangleMeasure_ae_mem L 1).mono hB)
  unfold physicalPair
  rw [rectangleMeasure,integral_prod _ h]
  simp_rw [marginal,integral_const_mul]

private theorem scalar_rect_weak {T L : ℝ} (a u D j : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hpa : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (hu : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative L (fun x => u (t,x)) (fun x => D (t,x)))
    (hj : Integrable j (activePriceMeasure T L))
    (hJ : j = fun w => a w*D w+(partialY a w+a w)*u w)
    (heq : TestsScalarForward T L a u)
    (htrace : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Function.Periodic ψ L →
      ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 T) ∧ m 0 = 0 ∧
        ∀ᵐ t ∂activeTimeMeasure T, m t = ∫ x in Icc 0 L, u (t,x)*ψ x) :
    TestsRealDivergence T L 1 (liftScalar u) (liftScalar j) 0 := by
  intro ψ hψ hper
  let f := marginal 1 ψ
  have hf := smooth_marginal 1 ψ hψ
  have hfp := periodic_marginal ψ L 1 hper.1
  obtain ⟨m,hm,h0,hpair⟩ := htrace f hf hfp
  refine ⟨m,hm,h0,?_,?_⟩
  · filter_upwards [hpair,hu] with t hp hu
    exact hp.trans (lifted_scalar_pair _ _ _ hu.1 hψ.continuous).symm
  intro β hβ
  have h := heq f hf hfp β hβ
  let W := fun t => ∫ x in Icc 0 L, j (t,x)*deriv f x
  have hfx : deriv f = marginal 1 (partialX ψ) := funext (fun x => (marginal_derivative 1 ψ hψ x).deriv)
  have e : ∀ᵐ t ∂activeTimeMeasure T,
      (∫ x in Icc 0 L, u (t,x)*(a (t,x)*(deriv (deriv f) x-deriv f x))) = -W t := by
    filter_upwards [hu] with t hu
    have ca : ContDiff ℝ ∞ (fun x => a (t,x)) := ha.comp (contDiff_const.prodMk contDiff_id)
    have h := periodic_divergence_pairing _ _ (fun x => a (t,x)) (fun x => -a (t,x)) f hu ca
      ca.continuous.neg hf (by simpa using hpa t 0)
      (by simpa using derivative_periodic f (deriv f) L hfp (fun x => (hf.differentiable (by simp) x).hasDerivAt) 0)
    have ea (x : ℝ) : deriv (fun z => a (t,z)) x = partialY a (t,x) :=
      (smooth_slice_derivative_y _ ha t x).deriv
    have e₁ (x : ℝ) : a (t,x)*deriv (deriv f) x + -a (t,x)*deriv f x =
        a (t,x)*(deriv (deriv f) x-deriv f x) := by ring
    simp_rw [e₁,ea,sub_neg_eq_add] at h
    simpa only [W,hJ] using h
  have ep : ∀ᵐ t ∂activeTimeMeasure T,
      deriv (β : ℝ → ℝ) t*(∫ x in Icc 0 L, u (t,x)*f x) +
        β t/2*(∫ x in Icc 0 L, u (t,x)*(a (t,x)*(deriv (deriv f) x-deriv f x))) =
      m t * deriv (β : ℝ → ℝ) t + (-(W t)/2)*β t := by
    filter_upwards [e,hpair] with t he hp
    rw [he,← hp]; ring
  rw [integral_congr_ae ep] at h
  have i₁ : Integrable (fun t => m t * deriv (β : ℝ → ℝ) t) (activeTimeMeasure T) :=
    ((hm.mul (β.property.1.continuous_deriv (by simp)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have i₂ : Integrable (fun t => -W t/2*β t) (activeTimeMeasure T) := by
    have hi := scalar_separated_integrable j hj (fun z => -β z.1/2*deriv f z.2)
      (((β.property.1.continuous.comp continuous_fst).neg.div_const 2).mul
        ((hf.continuous_deriv (by simp)).comp continuous_snd))
    apply hi.integral_prod_left.congr
    exact ae_of_all _ (fun t => by
      have hh (x : ℝ) : j (t,x)*(-β t/2*deriv f x) = (-β t/2)*(j (t,x)*deriv f x) := by ring
      simp_rw [hh,integral_const_mul]
      change -β t/2*W t = _
      ring)
  rw [integral_add i₁ i₂] at h
  have r : (∫ t, (-(physicalPair L 1 (fun z => liftScalar j (t,z)) (partialX ψ) +
        physicalPair L 1 (fun z => (0 : ℝ × (ℝ × ℝ) → ℝ) (t,z)) (partialY ψ))/2)*β t ∂activeTimeMeasure T) =
      ∫ t, -W t/2*β t ∂activeTimeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hj.prod_right_ae] with t ht
    have ea := lifted_scalar_pair L (fun x => j (t,x)) (partialX ψ) ht (smooth_partialX _ hψ).continuous
    simp only [Pi.zero_apply,physicalPair,zero_mul,integral_zero,add_zero]
    rw [← hfx] at ea
    change (-(physicalPair L 1 (fun z => j (t,z.1)) (partialX ψ))/2)*β t = _
    rw [ea]
  rw [r]
  linarith

/-- Scalar periodic uniqueness in the Sobolev class used by Proposition 15.7. -/
theorem scalar_periodic_difference_zero {T L a₀ : ℝ} (hT : 0 < T) (hL : 0 < L) (ha₀ : 0 < a₀)
    (a u D : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hpa : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (ha' : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, a₀ ≤ a (t,x))
    (hu : MemLp u 2 (activePriceMeasure T L)) (hD : MemLp D 2 (activePriceMeasure T L))
    (hgrad : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative L (fun x => u (t,x)) (fun x => D (t,x)))
    (heq : TestsScalarForward T L a u)
    (htrace : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Function.Periodic ψ L →
      ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 T) ∧ m 0 = 0 ∧
        ∀ᵐ t ∂activeTimeMeasure T, m t = ∫ x in Icc 0 L, u (t,x)*ψ x) :
    ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 L), u (t,x)=0 := by
  let w := fun z => partialY a z+a z
  have cw : Continuous w := ((smooth_partialY a ha).add ha).continuous
  let j := fun z => a z*D z+w z*u z
  have bound (F : ℝ × ℝ → ℝ) (cF : Continuous F) :
      ∃ B, 0 ≤ B ∧ ∀ z ∈ Icc 0 T ×ˢ Icc 0 L, ‖F z‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 T ×ˢ Icc 0 L) cF.continuousOn
    exact ⟨max B 0,le_max_right _ _,fun z hz => (hB z hz).trans (le_max_left _ _)⟩
  have act : ∀ᵐ z ∂activePriceMeasure T L, z ∈ Icc 0 T ×ˢ Icc 0 L := by
    have ht : ∀ᵐ z ∂activePriceMeasure T L, z.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hx : ∀ᵐ z ∂activePriceMeasure T L, z.2 ∈ Icc 0 L :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    exact (ht.and hx).mono (fun z h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩)
  obtain ⟨A,_,hA⟩ := bound a ha.continuous
  obtain ⟨B,hB,hW⟩ := bound w cw
  have ja := memLp_top_of_bound ha.continuous.aestronglyMeasurable A (act.mono hA)
  have jb := memLp_top_of_bound cw.aestronglyMeasurable B (act.mono hW)
  have hj : MemLp j 2 (activePriceMeasure T L) := (ja.mul (r := 2) hD).add (jb.mul hu)
  obtain ⟨U,_,rU⟩ := exists_rectangle_representative hL zero_lt_one _ (liftScalar_memLp _ hu)
  obtain ⟨X,iX,rX⟩ := exists_rectangle_representative hL zero_lt_one _ (liftScalar_memLp _ hD)
  obtain ⟨J,iJ,rJ⟩ := exists_rectangle_representative hL zero_lt_one _ (liftScalar_memLp _ hj)
  have rzero : ∀ᵐ z ∂rectangleMeasure L 1, (0 : RectangleState L 1) z = (0 : ℂ) := by
    have hc : ENNReal.ofReal L⁻¹ * ENNReal.ofReal (1:ℝ)⁻¹ ≠ 0 := by positivity
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact Lp.coeFn_zero ℂ 2 _
  have r₀ : RepresentsRectangle (T := T) (0 : ℝ → RectangleState L 1) 0 :=
    ae_of_all _ (fun t => rzero)
  have gX : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ _ ∂volume.restrict (Icc (0:ℝ) 1),
      HasPeriodicIntervalWeakDerivative L (fun x => u (t,x)) (fun x => D (t,x)) :=
    hgrad.mono (fun _ h => ae_of_all _ (fun _ => h))
  have gY : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 L),
      HasPeriodicIntervalWeakDerivative 1 (fun _ => u (t,x)) (fun _ => 0) :=
    ae_of_all _ (fun t => ae_of_all _ (fun x =>
      periodic_interval_weak_of_smooth 1 zero_lt_one _ _ contDiff_const (fun y => hasDerivAt_const y _) rfl))
  have hh := sliced_gradients_to_rectangle hL zero_lt_one U X 0 (liftScalar u) (liftScalar D) 0 rU rX r₀
    gX gY ((liftScalar_memLp _ hu).integrable (by norm_num)) ((liftScalar_memLp _ hD).integrable (by norm_num)) (integrable_zero _ _ _)
  have htest := scalar_rect_weak a u D j ha hpa hgrad (hj.integrable (by norm_num)) rfl heq htrace
  have hh' := real_divergence_to_rectangle hL zero_lt_one U J 0 _ _ 0 rU rJ r₀ htest
    ((liftScalar_memLp _ hj).integrable (by norm_num)) (integrable_zero _ _ _)
  obtain ⟨hac,h0,hE,hder⟩ := rectangle_divergence_energy hT hL zero_lt_one U X 0 J 0 iX (MemLp.zero) iJ
    (MemLp.zero) hh hh'
  let E := fun t => ∫ s in 0..t, -((⟪X s,J s⟫_ℂ).re+
    (⟪(0 : ℝ → RectangleState L 1) s,(0 : ℝ → RectangleState L 1) s⟫_ℂ).re)
  change AbsolutelyContinuousOnInterval E 0 T at hac
  change E 0 = 0 at h0
  have hdiff : ∀ᵐ t ∂activeTimeMeasure T, deriv E t ≤ (B^2/(2*a₀))*E t := by
    filter_upwards [hder,hE,rU,rX,rJ,ae_restrict_mem measurableSet_Ioc] with t hd he ru rx rj ht
    have ip := rectangle_real_inner hL zero_lt_one (X t) (J t) _ _ rx rj
    have ie := rectangle_real_inner hL zero_lt_one (U t) (U t) _ _ ru ru
    change deriv E t = _ at hd
    change ‖U t‖^2 = E t at he
    rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner (𝕜 := ℂ)] at ie
    rw [hd,← he,ip.2,ie.2]
    simp only [Pi.zero_apply,inner_zero_left,Complex.zero_re,add_zero,inv_one,mul_one]
    rw [← mul_neg,← integral_neg]
    conv_rhs => rw [mul_left_comm,← integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    apply integral_mono_ae ip.1.neg (ie.1.const_mul _)
    filter_upwards [rectangleMeasure_ae_mem L 1] with z hz
    change -(D (t,z.1)*j (t,z.1)) ≤ (B^2/(2*a₀))*(u (t,z.1)*u (t,z.1))
    have low := ha' t ⟨ht.1.le,ht.2⟩ z.1 hz.1
    have bw := hW (t,z.1) ⟨⟨ht.1.le,ht.2⟩,hz.1⟩
    have qw : w (t,z.1)^2 ≤ B^2 := by
      rw [Real.norm_eq_abs] at bw
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bw 2
    have young := sq_nonneg (a₀*D (t,z.1)+w (t,z.1)*u (t,z.1))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < 2*a₀ by positivity)).2
    dsimp [j]
    nlinarith only [young, mul_nonneg (sub_nonneg.mpr low) (sq_nonneg (D (t,z.1))),
      mul_nonneg (sub_nonneg.mpr low) (mul_nonneg ha₀.le (sq_nonneg (D (t,z.1)))),
      mul_nonneg (sub_nonneg.mpr qw) (sq_nonneg (u (t,z.1))),
      sq_nonneg (a₀*D (t,z.1))]
  have hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t := by
    apply continuous_interval_nonnegative_of_ae E T hT
      (by simpa only [uIcc_of_le hT.le] using hac.continuousOn)
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hE] with t he
    change ‖U t‖^2 = E t at he
    rw [← he]; exact sq_nonneg _
  have hz := energy_zero_of_differential_bound hT.le E (fun _ => B^2/(2*a₀))
    hac intervalIntegrable_const h0 hnonneg hdiff
  filter_upwards [hE,rU,ae_restrict_mem measurableSet_Ioc] with t ht hrep hmem
  have hzero : U t = 0 := by
    have hh : ‖U t‖^2 = 0 := ht.trans (hz t ⟨hmem.1.le,hmem.2⟩)
    simpa using hh
  have nzero : ∀ᵐ z ∂rectangleMeasure L 1, U t z = (0 : ℂ) := hzero.symm ▸ rzero
  have h := Measure.ae_ae_of_ae_prod (hrep.and nzero)
  filter_upwards [h] with x hex
  have hpos : (volume.restrict (Icc (0:ℝ) 1)) ≠ 0 := by
    intro hn
    have he := congrArg (fun μ : Measure ℝ => μ univ) hn
    simp [Measure.restrict_apply,Real.volume_Icc] at he
  have : (ae (volume.restrict (Icc (0:ℝ) 1))).NeBot := ae_neBot.mpr hpos
  obtain ⟨y,hy⟩ := hex.exists
  exact Complex.ofReal_eq_zero.mp (hy.1.symm.trans hy.2)

private theorem scalar_forward_sub {T L : ℝ} (a p q : ℝ × ℝ → ℝ)
    (ha : Continuous a) (ip : Integrable p (activePriceMeasure T L))
    (iq : Integrable q (activePriceMeasure T L))
    (hp : TestsScalarForward T L a p) (hq : TestsScalarForward T L a q) :
    TestsScalarForward T L a (p-q) := by
  intro ψ hψ hper β hs
  let W := fun z : ℝ × ℝ => a z*(deriv (deriv ψ) z.2-deriv ψ z.2)
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have hw : Continuous W := ha.mul (((hψ'.continuous_deriv (by simp)).sub hψ'.continuous).comp continuous_snd)
  let m := fun (f : ℝ × ℝ → ℝ) t => deriv (β : ℝ → ℝ) t*(∫ x in Icc 0 L, f (t,x)*ψ x) +
    β t/2*(∫ x in Icc 0 L, f (t,x)*W (t,x))
  have hm (f : ℝ × ℝ → ℝ) (hf : Integrable f (activePriceMeasure T L)) :
      Integrable (m f) (activeTimeMeasure T) := by
    have e₁ := scalar_separated_integrable f hf (fun z => deriv (β : ℝ → ℝ) z.1*ψ z.2)
      (((β.property.1.continuous_deriv (by simp)).comp continuous_fst).mul (hψ.continuous.comp continuous_snd))
    have e₂ := scalar_separated_integrable f hf (fun z => β z.1/2*W z)
      (((β.property.1.continuous.comp continuous_fst).div_const 2).mul hw)
    apply (e₁.integral_prod_left.add e₂.integral_prod_left).congr
    exact ae_of_all _ (fun t => by
      have e₁ (x : ℝ) : f (t,x)*(deriv (β : ℝ → ℝ) t*ψ x) = deriv (β : ℝ → ℝ) t*(f (t,x)*ψ x) := by ring
      have e₂ (x : ℝ) : f (t,x)*(β t/2*W (t,x)) = β t/2*(f (t,x)*W (t,x)) := by ring
      simp only [m,Pi.add_apply,e₁,e₂,integral_const_mul])
  have e : m (p-q) =ᵐ[activeTimeMeasure T] fun t => m p t - m q t := by
    have iP := scalar_separated_integrable _ ip _ (hψ.continuous.comp continuous_snd)
    have iQ := scalar_separated_integrable _ iq _ (hψ.continuous.comp continuous_snd)
    have jP := scalar_separated_integrable _ ip W hw
    have jQ := scalar_separated_integrable _ iq W hw
    filter_upwards [iP.prod_right_ae,iQ.prod_right_ae,jP.prod_right_ae,jQ.prod_right_ae] with t iP iQ jP jQ
    change Integrable (fun x => p (t,x)*ψ x) (volume.restrict (Icc 0 L)) at iP
    change Integrable (fun x => q (t,x)*ψ x) (volume.restrict (Icc 0 L)) at iQ
    simp only [m,Pi.sub_apply,sub_mul,integral_sub iP iQ,integral_sub jP jQ]
    ring
  change (∫ t, m (p-q) t ∂activeTimeMeasure T)=0
  have ep : (∫ t, m p t ∂activeTimeMeasure T) = 0 := hp ψ hψ hper β hs
  have eq : (∫ t, m q t ∂activeTimeMeasure T) = 0 := hq ψ hψ hper β hs
  rw [integral_congr_ae e,integral_sub (hm p ip) (hm q iq),ep,eq,sub_self]

/-- Lemma 13.4 in the weak Sobolev class required by Proposition 15.7. -/
theorem projected_marginal_eq_classical (d : SmoothPeriodicScalarInput) {Ly δ a₀ : ℝ}
    (hy : 0 < Ly) (hδ : δ < 1) (ha₀ : 0 < a₀)
    (ha : ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc 0 d.L, a₀ ≤ d.a (t,x))
    (s b v : ℝ × ℝ → ℝ) (hv : Measurable v)
    (hv' : ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (p : PeriodicDensitySolution d.T d.L Ly d.a s b v)
    (p₀ : ℝ × ℝ → ℝ) (ip₀ : Integrable p₀ (rectangleMeasure d.L Ly))
    (np₀ : ∀ᵐ z ∂rectangleMeasure d.L Ly, 0 ≤ p₀ z)
    (h₀ : (p.law 0 : Measure _) = ((rectangleMeasure d.L Ly).withDensity
      (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint d.L Ly))
    (hr : ∀ᵐ x ∂volume.restrict (Icc 0 d.L), (∫ y in Icc 0 Ly, p₀ (x,y)) = d.r x) :
    ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      priceMarginalDensity Ly p.p t x = d.classicalDensity.jet 0 (t,x) ∧
        priceMarginalDensity Ly p.x t x = d.classicalDensity.jet 1 (t,x) := by
  let q := fun z : ℝ × ℝ => priceMarginalDensity Ly p.p z.1 z.2
  let Q := fun z : ℝ × ℝ => priceMarginalDensity Ly p.x z.1 z.2
  let C := d.classicalDensity
  let e := measurePreserving_prodAssoc (activeTimeMeasure d.T) (volume.restrict (Icc 0 d.L))
    (volume.restrict (Icc 0 Ly))
  have mq : MemLp q 2 (activePriceMeasure d.T d.L) :=
    marginal_memLp_two _ _ _ (p.p_L2.comp_measurePreserving e)
  have mQ : MemLp Q 2 (activePriceMeasure d.T d.L) :=
    marginal_memLp_two _ _ _ (p.x_L2.comp_measurePreserving e)
  have mC (n : ℕ) : MemLp (C.jet n) 2 (activePriceMeasure d.T d.L) := by
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 d.T ×ˢ Icc 0 d.L) (C.continuous n).continuousOn
    have ht : ∀ᵐ z ∂activePriceMeasure d.T d.L, z.1 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hx : ∀ᵐ z ∂activePriceMeasure d.T d.L, z.2 ∈ Icc 0 d.L :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    exact MemLp.of_bound (C.continuous n).aestronglyMeasurable B
      ((ht.and hx).mono (fun z h => hB z ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩))
  have qgrad : ∀ᵐ t ∂activeTimeMeasure d.T,
      HasPeriodicIntervalWeakDerivative d.L (fun x => q (t,x)) (fun x => Q (t,x)) := by
    filter_upwards [p.dx.1.prod_right_ae,p.dx.2.1.prod_right_ae,
      Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres d.T d.L Ly d.hL hy _ _ p.dx)]
      with t hp hx hs
    exact periodic_interval_weak_marginal _ _ _ _ hp hx hs
  have cgrad (t : ℝ) : HasPeriodicIntervalWeakDerivative d.L (fun x => C.jet 0 (t,x)) (fun x => C.jet 1 (t,x)) :=
    periodic_interval_weak_of_smooth _ d.hL _ _ (C.smooth_space 0 t) (C.spatial 0 t)
      (by simpa using C.periodic 0 t 0)
  have dgrad : ∀ᵐ t ∂activeTimeMeasure d.T, HasPeriodicIntervalWeakDerivative d.L
      (fun x => (q-C.jet 0) (t,x)) (fun x => (Q-C.jet 1) (t,x)) := by
    filter_upwards [qgrad] with t hq
    have hc := cgrad t
    refine ⟨hq.1.sub hc.1,hq.2.1.sub hc.2.1,?_⟩
    intro G hG hper
    have bound (g : ℝ → ℝ) (hg : Continuous g) (f : ℝ → ℝ) (hf : IntegrableOn f (Icc 0 d.L)) :
        IntegrableOn (fun x => f x*g x) (Icc 0 d.L) := by
      obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 d.L) hg.continuousOn
      exact hf.mul_bdd hg.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hB)
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (bound _ hG.continuous _ hq.2.1) (bound _ hG.continuous _ hc.2.1),
      integral_sub (bound _ (hG.continuous_deriv (by simp)) _ hq.1) (bound _ (hG.continuous_deriv (by simp)) _ hc.1),
      hq.2.2 G hG hper,hc.2.2 G hG hper]
    ring
  have hw : TestsScalarForward d.T d.L d.a q :=
    scalar_marginal_from_forward (sub_pos.mpr hδ) _ _ _ _ _ d.smooth_a.continuous hv hv'
      p.dx.1 p.nonnegative p.forward
  have hg := scalar_forward_sub _ _ _ d.smooth_a.continuous (mq.integrable (by norm_num))
    ((mC 0).integrable (by norm_num)) hw (classical_scalar_forward d)
  have he := scalar_periodic_difference_zero d.hT d.hL ha₀ d.a (q-C.jet 0) (Q-C.jet 1)
    d.smooth_a d.periodic_a ha (mq.sub (mC 0)) (mQ.sub (mC 1)) dgrad hg
  have em : ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L), q (t,x) = C.jet 0 (t,x) := by
    apply (he ?_).mono (fun _ h => h.mono (fun _ hx => sub_eq_zero.mp hx))
    intro ψ hψ hper
    let f : C(UnitAddCircle,ℝ) := ⟨fun z => scalarCircleField d.L (fun w => ψ w.2)
      (fun _ => hper) (0,z), (scalarCircleField_continuous _ _ (hψ.continuous.comp continuous_snd)
        (fun _ => hper)).comp (continuous_const.prodMk continuous_id)⟩
    let F : C(UnitAddTorus (Fin 2),ℝ) := ⟨fun z => f (z 0),f.continuous.comp (continuous_apply 0)⟩
    have ff (x : ℝ) : f ((x/d.L : ℝ) : UnitAddCircle) = ψ x :=
      scalarCircleField_coe _ d.hL (fun w : ℝ × ℝ => ψ w.2) (fun _ => hper) 0 x
    have FF (z : ℝ × ℝ) : F (normalizedTorusPoint d.L Ly z) = ψ z.1 := ff z.1
    let m := fun t => ∫ z, F z ∂(p.law t : Measure _)
    let n := fun t => ∫ z, f z ∂(d.weakLaw t : Measure _)
    refine ⟨m-n,?_,?_,?_⟩
    · exact ((ProbabilityMeasure.continuous_integral_continuousMap F).comp_continuousOn p.narrow).sub
        ((ProbabilityMeasure.continuous_integral_continuousMap f).comp d.weakLaw_continuous).continuousOn
    · have h := torus_density_moment _ ip₀.aemeasurable np₀ _ h₀ _ F FF
      change m 0 = _ at h
      rw [Pi.sub_apply,h]
      unfold n
      rw [d.weakLaw_initial f]
      simp_rw [ff]
      rw [physicalPair,marginal_test_pair p₀ ψ ip₀ hψ.continuous]
      rw [integral_congr_ae (hr.mono (fun x hx => congrArg (·*ψ x) hx)),sub_self]
    · filter_upwards [p.occupation,p.dx.1.prod_right_ae,Measure.ae_ae_of_ae_prod p.nonnegative,
        ae_restrict_mem measurableSet_Ioc,qgrad] with t hl hp hn ht hq
      have hm := torus_density_moment _ hp.aemeasurable hn _ hl _ F FF
      have hm' := marginal_test_pair _ ψ hp hψ.continuous
      have hc : Continuous (fun x => C.jet 0 (t,x)) := (C.continuous 0).comp (continuous_const.prodMk continuous_id)
      have ht' : t ∈ Icc 0 d.T := ⟨ht.1.le,ht.2⟩
      have en : n t = ∫ x in Icc 0 d.L, C.jet 0 (t,x)*ψ x := by
        unfold n
        have hmap : Continuous (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle)) :=
          continuous_quotient_mk'.comp (continuous_id.div_const d.L)
        rw [← C.law t ht',integral_map_of_stronglyMeasurable hmap.measurable f.continuous.stronglyMeasurable,
          integral_withDensity_ofReal _ _ hc.aemeasurable (ae_of_all _ (fun x => (C.positive t ht' x).le))]
        simp only [ff]
      change m t = _ at hm
      change m t-n t = _
      rw [hm,en]
      unfold physicalPair
      rw [hm']
      simp only [Pi.sub_apply,sub_mul]
      obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 d.L) hψ.continuous.continuousOn
      have hB' : ∀ᵐ x ∂volume.restrict (Icc 0 d.L), ‖ψ x‖ ≤ B :=
        (ae_restrict_mem measurableSet_Icc).mono hB
      exact (integral_sub (hq.1.mul_bdd hψ.continuous.aestronglyMeasurable hB')
        ((cgrad t).1.mul_bdd hψ.continuous.aestronglyMeasurable hB')).symm
  filter_upwards [em,qgrad] with t hm hq
  exact hm.and ((hq.congr hm Filter.EventuallyEq.rfl).derivative_unique (cgrad t) d.hL)

end LSV.CommonMarginal
