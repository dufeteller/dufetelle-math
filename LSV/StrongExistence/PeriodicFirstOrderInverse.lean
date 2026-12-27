/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalScalarEnergy
import LSV.StrongExistence.PeriodicWeakConditionalMoment
import LSV.StrongExistence.Proposition157Marginal

/-! Inversion of the first-order periodic test operator used to
identify the spatial derivative of the time-integrated price flux. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Smooth periodic data admit a smooth periodic solution of (u'+u=f). -/
theorem exists_periodic_deriv_add_eq (L : ℝ) (hL : 0 < L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f L) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ Function.Periodic u L ∧ ∀ x, deriv u x+u x=f x := by
  let F := fun x => Real.exp x*f x
  let G := fun x => ∫ y in 0..x, F y
  let C := G L/(Real.exp L-1)
  let u := fun x => Real.exp (-x)*(C+G x)
  have hF : ContDiff ℝ ∞ F := Real.contDiff_exp.mul hf
  have hG (x : ℝ) : HasDerivAt G (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable 0 x)
      hF.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuous.continuousAt
  have hGs : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hG x).differentiableAt, (funext fun x => (hG x).deriv) ▸ hF⟩
  have hex : Real.exp L-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)).ne'
  have heC : C+G L=Real.exp L*C := by
    dsimp [C]
    field_simp [hex]
    ring
  have hShift (x : ℝ) : G (x+L)=G L+Real.exp L*G x := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hF.continuous.intervalIntegrable (μ := volume) 0 L)
      (hF.continuous.intervalIntegrable (μ := volume) L (x+L))
    have translate : (∫ y in L..x+L, F y) = Real.exp L*G x := by
      calc
        _ = ∫ y in 0..x, F (y+L) := by
          simpa only [zero_add] using (intervalIntegral.integral_comp_add_right (a := 0) (b := x) F L).symm
        _ = Real.exp L*G x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro y _
          simp only [F,Real.exp_add,hp y]
          ring
    change (∫ y in 0..x+L, F y) = _
    rw [← hsplit,translate]
  refine ⟨u,(Real.contDiff_exp.comp (contDiff_id.neg)).mul (contDiff_const.add hGs),?_,?_⟩
  · intro x
    unfold u
    rw [hShift,neg_add,Real.exp_add,← add_assoc,heC,← mul_add]
    have hn : Real.exp (-L)*Real.exp L=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [mul_assoc,← mul_assoc (Real.exp (-L)),hn,one_mul]
  · intro x
    have h₁ : HasDerivAt u (Real.exp (-x)*(-1)*(C+G x)+Real.exp (-x)*F x) x :=
      ((hasDerivAt_id x).neg.exp).mul ((hG x).const_add C)
    rw [h₁.deriv]
    dsimp [u,F]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos x).ne']
    ring

/-- The adjoint test operator (u-u') has the same periodic range. -/
theorem exists_periodic_sub_deriv_eq (L : ℝ) (hL : 0 < L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f L) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ Function.Periodic u L ∧ ∀ x, u x-deriv u x=f x := by
  let g := fun x => f (-x)
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_id.neg
  have hgP : Function.Periodic g L := by
    intro x
    change f (-(x+L))=f (-x)
    rw [neg_add]
    exact hp.neg (-x)
  obtain ⟨v,hv,hvP,he⟩ := exists_periodic_deriv_add_eq L hL g hg hgP
  let u := fun x => v (-x)
  refine ⟨u,hv.comp contDiff_id.neg,?_,?_⟩
  · intro x
    change v (-(x+L))=v (-x)
    rw [neg_add]
    exact hvP.neg (-x)
  · intro x
    have hd : deriv u x = deriv v (-x)*(-1) := ((hv.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).deriv
    change u x-deriv u x=f x
    rw [hd]
    have he := he (-x)
    dsimp only [g,u] at he ⊢
    rw [neg_neg] at he
    linarith

/-- The absolutely continuous periodic solution of (w'+w=2r)
for integrable data on one period. -/
def periodicFirstOrderValue (L : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  let I := fun t => ∫ y in 0..t, Real.exp y*(2*r y)
  Real.exp (-x)*(I L/(Real.exp L-1)+I x)

theorem periodicFirstOrderValue_weak {L : ℝ} (hL : 0 < L)
    (r : ℝ → ℝ) (hr : IntegrableOn r (Icc 0 L)) :
    HasPeriodicIntervalWeakDerivative L (periodicFirstOrderValue L r)
      (fun x => 2*r x-periodicFirstOrderValue L r x) := by
  let f := fun y => Real.exp y*(2*r y)
  let I := fun t => ∫ y in 0..t, f y
  let C := I L/(Real.exp L-1)
  let w := periodicFirstOrderValue L r
  have hex : Real.exp L-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)).ne'
  have hf : IntegrableOn f (Icc 0 L) := by
    refine (hr.const_mul 2).bdd_mul (c := Real.exp L) Real.continuous_exp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hx.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).2 hf
  have hI := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) 0 L :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => C)).contDiffOn.absolutelyContinuousOnInterval
  have he : AbsolutelyContinuousOnInterval (fun x : ℝ => Real.exp (-x)) 0 L :=
    (Real.contDiff_exp.comp contDiff_id.neg : ContDiff ℝ 1 (fun x : ℝ => Real.exp (-x))).contDiffOn.absolutelyContinuousOnInterval
  have hw : AbsolutelyContinuousOnInterval w 0 L := he.fun_mul (hC.add hI)
  have heC : C+I L=Real.exp L*C := by
    dsimp [C]
    field_simp [hex]
    ring
  have hp : w L=w 0 := by
    change Real.exp (-L)*(C+I L)=Real.exp (-0)*(C+I 0)
    rw [heC,neg_zero,Real.exp_zero,one_mul,show I 0=0 by simp [I],add_zero]
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  apply periodic_interval_weak_of_ac L hL w _ w Filter.EventuallyEq.rfl hw hp
  filter_upwards [ae_restrict_of_ae (s := Icc 0 L) hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Icc] with x hx hx'
  have hd := hx (by rwa [uIcc_of_le hL.le]) 0 left_mem_uIcc
  have hh : HasDerivAt w (Real.exp (-x)*(-1)*(C+I x)+Real.exp (-x)*f x) x :=
    ((hasDerivAt_id x).neg.exp).mul (hd.const_add C)
  refine hh.congr_deriv ?_
  change _=2*r x-Real.exp (-x)*(C+I x)
  dsimp only [f]
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos x).ne']
  ring

/-- The first-order inverse is bounded from cell (L^1) to cell
(L^∞), uniformly with respect to the input. -/
theorem periodicFirstOrderValue_bound {L : ℝ} (hL : 0 < L)
    (r : ℝ → ℝ) (hr : IntegrableOn r (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |periodicFirstOrderValue L r x| ≤
      (2*Real.exp L*((Real.exp L-1)⁻¹+1))*(∫ y in Icc 0 L, |r y|) := by
  let F := fun y => Real.exp y*(2*r y)
  let A := (2*Real.exp L)*(∫ y in Icc 0 L, |r y|)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))
  have hk : 0 < Real.exp L-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)
  have h (z : ℝ) (hz : z ∈ Icc 0 L) : |∫ y in 0..z, F y| ≤ A := by
    have hg : Integrable (fun y => (2*Real.exp L)*|r y|) (volume.restrict (Icc 0 L)) := by
      simpa only [Real.norm_eq_abs] using ((show Integrable r (volume.restrict (Icc 0 L)) from hr).norm.const_mul (2*Real.exp L))
    refine (intervalIntegral.abs_integral_le_integral_abs hz.1).trans ?_
    have hb : ∀ᵐ y ∂volume.restrict (Icc 0 z), |F y| ≤ (2*Real.exp L)*|r y| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simp only [F,abs_mul,abs_of_pos (Real.exp_pos y),abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hy.2.trans hz.2)) (abs_nonneg (r y))
      linarith
    have hsub : Icc (0:ℝ) z ⊆ Icc 0 L := Icc_subset_Icc_right hz.2
    have hg₀ : IntegrableOn (fun y : ℝ => (2*Real.exp L)*|r y|) (Icc 0 L) volume := hg
    have hg' := hg₀.mono_set hsub
    have hi : IntegrableOn (fun y => |F y|) (Icc 0 z) :=
      hg'.mono' (by
        simpa only [Real.norm_eq_abs,F,Pi.mul_apply] using ((Real.continuous_exp.aestronglyMeasurable.mul
          ((hr.mono_set hsub).aestronglyMeasurable.const_mul 2)).norm))
        (hb.mono (fun _ h => by simpa only [Real.norm_eq_abs,abs_abs] using h))
    rw [intervalIntegral.integral_of_le hz.1,← integral_Icc_eq_integral_Ioc]
    exact (integral_mono_ae hi hg' hb).trans ((setIntegral_mono_set hg (ae_of_all _ (fun _ => by positivity))
      hsub.eventuallyLE).trans_eq (integral_const_mul _ _))
  unfold periodicFirstOrderValue
  dsimp only
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ((abs_add_le ..).trans ?_)
  rw [abs_div,abs_of_pos hk]
  calc
    _ ≤ A/(Real.exp L-1)+A :=
      add_le_add (div_le_div_of_nonneg_right (h L ⟨hL.le,le_rfl⟩) hk.le) (h x hx)
    _ = _ := by dsimp [A]; rw [div_eq_mul_inv]; ring

/-- The periodic inverse preserves the joint (L^2) budget when the
right-hand side depends measurably on a parameter. -/
theorem periodicFirstOrderValue_memLp_two {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {L : ℝ} (hL : 0 < L)
    (f : X × ℝ → ℝ) (hf : Measurable f)
    (h₂ : MemLp f 2 (μ.prod (volume.restrict (Icc 0 L)))) :
    MemLp (fun tx : X × ℝ => periodicFirstOrderValue L (fun y => f (tx.1,y)) tx.2) 2
      (μ.prod (volume.restrict (Icc 0 L))) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 L)
  let G := fun tx : X × ℝ => ∫ y in Ioc 0 tx.2, Real.exp y*(2*f (tx.1,y))
  let C := fun t => G (t,L)/(Real.exp L-1)
  let W := fun tx : X × ℝ => Real.exp (-tx.2)*(C tx.1+G tx)
  let c := 2*Real.exp L*((Real.exp L-1)⁻¹+1)
  have hc : MeasurableSet {w : (X × ℝ) × ℝ | w.2 ∈ Ioc 0 w.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  have hg : StronglyMeasurable G := by
    let H := fun w : (X × ℝ) × ℝ => Real.exp w.2*(2*f (w.1.1,w.2))
    have hH : Measurable H := (Real.measurable_exp.comp measurable_snd).mul
      (measurable_const.mul (hf.comp (measurable_fst.fst.prodMk measurable_snd)))
    have hh := (hH.indicator hc).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hh using 1
    funext w
    change (∫ y in Ioc 0 w.2, Real.exp y*(2*f (w.1,y))) =
      ∫ y, ({z : (X × ℝ) × ℝ | z.2 ∈ Ioc 0 z.1.2}.indicator H) (w,y)
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  have hm : StronglyMeasurable W :=
    ((Real.measurable_exp.comp measurable_snd.neg).stronglyMeasurable).mul
      (((hg.measurable.comp (measurable_fst.prodMk measurable_const)).div_const _).stronglyMeasurable.add hg)
  have ht : ∀ᵐ tx : X × ℝ ∂μ.prod ν, tx.2 ∈ Icc 0 L :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have he : W =ᵐ[μ.prod ν] fun tx => periodicFirstOrderValue L (fun y => f (tx.1,y)) tx.2 := by
    filter_upwards [ht] with tx ht
    dsimp [W,C,G,periodicFirstOrderValue]
    rw [intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_of_le ht.1]
  have hb := (CommonMarginal.marginal_memLp_two μ ν (fun w => |f w|)
    (by simpa only [Real.norm_eq_abs] using h₂.norm)).const_mul c
  apply (hb.comp_fst ν).mono' (hm.aestronglyMeasurable.congr he)
  filter_upwards [ht,Measure.quasiMeasurePreserving_fst.ae
    ((h₂.integrable (by norm_num)).prod_right_ae)] with tx ht htx
  change ‖periodicFirstOrderValue L (fun y => f (tx.1,y)) tx.2‖ ≤ c*(∫ y, |f (tx.1,y)| ∂ν)
  rw [Real.norm_eq_abs]
  exact periodicFirstOrderValue_bound hL (fun y => f (tx.1,y)) htx ht

/-- Each periodic test of the weak derivative can be recovered by
testing the integrated scalar equation with its first-order preimage. -/
theorem periodic_integrated_flux_test_pair {L : ℝ} (r V w ψ φ : ℝ → ℝ)
    (ir : IntegrableOn r (Icc 0 L))
    (hw : HasPeriodicIntervalWeakDerivative L w (fun x => 2*r x-w x))
    (hφ : ContDiff ℝ ∞ φ) (hφp : Function.Periodic φ L)
    (hh : ∀ x, φ x-deriv φ x=ψ x)
    (he : 2*(∫ x in Icc 0 L, r x*φ x) =
        ∫ x in Icc 0 L, V x*(deriv (deriv φ) x-deriv φ x)) :
    (∫ x in Icc 0 L, w x*ψ x)=-(∫ x in Icc 0 L, V x*deriv ψ x) := by
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2
  have hψeq : ψ=fun x => φ x-deriv φ x := funext (fun x => (hh x).symm)
  have hd (x : ℝ) : deriv ψ x=deriv φ x-deriv (deriv φ) x := by
    rw [hψeq]
    exact ((hφ.differentiable (by simp) x).hasDerivAt.sub
      (hφ'.differentiable (by simp) x).hasDerivAt).deriv
  have iMul (F G : ℝ → ℝ) (iF : IntegrableOn F (Icc 0 L)) (cG : Continuous G) :
      IntegrableOn (fun x => F x*G x) (Icc 0 L) := by
    obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) L)).exists_bound_of_continuousOn cG.continuousOn
    exact iF.mul_bdd cG.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hB)
  have h := hw.2.2 φ hφ (by simpa only [zero_add] using hφp 0)
  have iR := (iMul r φ ir hφ.continuous).const_mul 2
  have hD : (∫ x in Icc 0 L, (2*r x-w x)*φ x) =
      2*(∫ x in Icc 0 L, r x*φ x)-(∫ x in Icc 0 L, w x*φ x) := by
    calc
      _ = ∫ x in Icc 0 L, 2*(r x*φ x)-w x*φ x := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = _ := by rw [integral_sub iR (iMul w φ hw.1 hφ.continuous),integral_const_mul]
  rw [hD] at h
  have lhs : (∫ x in Icc 0 L, w x*ψ x)=
      (∫ x in Icc 0 L, w x*φ x)-∫ x in Icc 0 L, w x*deriv φ x := by
    rw [← integral_sub (iMul w φ hw.1 hφ.continuous) (iMul w (deriv φ) hw.1 hφ'.continuous)]
    simp_rw [hψeq,mul_sub]
  rw [lhs]
  have rhs : -(∫ x in Icc 0 L, V x*deriv ψ x)=
      ∫ x in Icc 0 L, V x*(deriv (deriv φ) x-deriv φ x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp only; rw [hd]; ring)
  rw [rhs,← he]
  linarith

/-- If the tested scalar equation identifies (V_{xx}+V_x=2r),
the periodic solution of (w_x+w=2r) is the weak derivative of (V). -/
theorem periodic_integrated_flux_weak_derivative {L : ℝ} (hL : 0 < L)
    (r V w : ℝ → ℝ)
    (ir : IntegrableOn r (Icc 0 L)) (iV : IntegrableOn V (Icc 0 L))
    (hw : HasPeriodicIntervalWeakDerivative L w (fun x => 2*r x-w x))
    (he : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ L →
      2*(∫ x in Icc 0 L, r x*φ x) =
        ∫ x in Icc 0 L, V x*(deriv (deriv φ) x-deriv φ x)) :
    HasPeriodicIntervalWeakDerivative L V w := by
  have hp (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψp : Function.Periodic ψ L) :
      (∫ x in Icc 0 L, w x*ψ x)=-(∫ x in Icc 0 L, V x*deriv ψ x) := by
    obtain ⟨φ,hφ,hφp,hh⟩ := exists_periodic_sub_deriv_eq L hL ψ hψ hψp
    exact periodic_integrated_flux_test_pair r V w ψ φ ir hw hφ hφp hh (he φ hφ hφp)
  have hm : (∫ x in Icc 0 L, w x)=0 := by
    simpa only [mul_one,deriv_const,mul_zero,integral_zero,neg_zero] using
      hp (fun _ => 1) contDiff_const (fun _ => rfl)
  have hc : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 L →
      -(∫ x, V x*deriv (φ : ℝ → ℝ) x)=∫ x, w x*φ x := by
    intro φ hφ
    obtain ⟨F,hF,hper,heq⟩ := smooth_periodic_coordinate_extension (φ : ℝ → ℝ) φ.property.1 φ.property.2
      (ContinuousLinearMap.id ℝ ℝ) 1 rfl L hL hφ
    have h := hp F hF (fun z => by simpa only [smul_eq_mul,mul_one] using hper z)
    have h₁ : (∫ x in Icc 0 L, w x*F x)=∫ x, w x*φ x := by
      have hz : (∫ x in Icc 0 L, w x*φ x)=∫ x, w x*φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          change w x*φ x=0
          rw [image_eq_zero_of_notMem_tsupport (fun hz => hx (Ioo_subset_Icc_self (hφ hz))),mul_zero])
      rw [← hz]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [(heq x hx).eq_of_nhds]
    have h₂ : (∫ x in Icc 0 L, V x*deriv F x)=∫ x, V x*deriv (φ : ℝ → ℝ) x := by
      have hz : (∫ x in Icc 0 L, V x*deriv (φ : ℝ → ℝ) x)=∫ x, V x*deriv (φ : ℝ → ℝ) x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          change V x*deriv (φ : ℝ → ℝ) x=0
          rw [Function.notMem_support.mp (fun hz => hx (Ioo_subset_Icc_self
            (hφ (support_deriv_subset hz)))),mul_zero])
      rw [← hz]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [(heq x hx).deriv_eq]
    rwa [h₁,h₂,eq_comm] at h
  obtain ⟨P,hP,hac,hper,hd⟩ := weak_periodic_interval_ac_representative V w L hL iV hw.1 hc hm
  exact periodic_interval_weak_of_ac L hL V w P hP hac hper hd

end LSV
