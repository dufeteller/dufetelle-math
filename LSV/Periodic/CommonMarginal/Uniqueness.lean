/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Scalar
import LSV.StrongExistence.SmoothPeriodicCylinderExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Proposition 15.7 of Local Stochastic Volatility Models, v0.21. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

private def factorShape (L : ℝ) (f : ℝ → ℝ) : Shape L :=
  by classical exact if h : MemLp f ∞ (fibreMeasure L) then h.toLp f else 0

private theorem factorShape_rep {L : ℝ} {f : ℝ → ℝ} (hf : MemLp f ∞ (fibreMeasure L)) :
    factorShape L f =ᵐ[fibreMeasure L] f := by
  classical
  simpa only [factorShape,dite_eq_left hf] using hf.coeFn_toLp

private theorem real_fibre_norm {L : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (fibreMeasure L)) :
    ‖realFibre L f‖^2 = ∫ y, (f y)^2 ∂fibreMeasure L := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realFibre_rep hf] with y h
  simp [h,pow_two]

set_option maxHeartbeats 1500000 in
/-- Nonlinear uniqueness for the two calibrated density flows. The price
marginal and its derivative come from Lemma 13.4 for the common initial law.
Each current uses its own conditional moment. -/
theorem proposition157 (d : SmoothPeriodicScalarInput) {Ly δ P a₀ η₀ : ℝ}
    (hy : 0 < Ly) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hP : 0 ≤ P)
    (ha₀ : 0 < a₀) (hη₀ : 0 < η₀)
    (hc : 0 < (1-δ)/(1+δ)-(1+δ)*δ*P*Real.sqrt Ly/(1-δ)^2)
    (ha : ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc 0 d.L, a₀ ≤ d.a (t,x))
    (η b v : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hb : ContDiff ℝ ∞ b)
    (perη : ∀ t, Function.Periodic (fun y => η (t,y)) Ly)
    (lowη : ∀ t ∈ Icc 0 d.T, ∀ y ∈ Icc 0 Ly, η₀ ≤ η (t,y))
    (hv : Measurable v) (hv' : ∀ᵐ t ∂activeTimeMeasure d.T,
      ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (P₁ P₂ : PeriodicDensitySolution d.T d.L Ly d.a (fun z => η z^2) b v)
    (p₀ : ℝ × ℝ → ℝ) (ip₀ : MemLp p₀ 2 (rectangleMeasure d.L Ly))
    (np₀ : ∀ᵐ z ∂rectangleMeasure d.L Ly, 0 ≤ p₀ z)
    (h₀ : ∀ S ∈ ({P₁,P₂} : Set _), (S.law 0 : Measure _) = ((rectangleMeasure d.L Ly).withDensity
      (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint d.L Ly))
    (hr : ∀ᵐ x ∂volume.restrict (Icc 0 d.L), (∫ y in Icc 0 Ly, p₀ (x,y)) = d.r x)
    (hcond : ∀ S ∈ ({P₁,P₂} : Set _), ∀ᵐ t ∂activeTimeMeasure d.T,
      ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
        (∫ y in Icc 0 Ly, (S.p (t,(x,y))/d.classicalDensity.jet 0 (t,x))^2) ≤ P^2)
    (g : ℝ → ℝ) (hg : MemLp g 2 (activeTimeMeasure d.T))
    (hg' : ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      Real.sqrt (∫ y in Icc 0 Ly, (P₂.x (t,(x,y)))^2) ≤ g t) :
    P₁.p =ᵐ[activeRectMeasure d.T d.L Ly] P₂.p ∧ EqOn P₁.law P₂.law (Icc 0 d.T) := by
  let s := fun z => η z^2
  have hs : ContDiff ℝ ∞ s := hη.pow 2
  have hps : ∀ t, Function.Periodic (fun y => s (t,y)) Ly :=
    fun t y => congrArg (· ^ (2:ℕ)) (perη t y)
  let C := d.classicalDensity
  let q := fun t x => C.jet 0 (t,x)
  let Q := fun t x => C.jet 1 (t,x)
  let a := fun t x => d.a (t,x)
  let a₁ := fun t x => partialY d.a (t,x)+d.a (t,x)
  let k := fun z => partialY s z-2*b z
  have ck : Continuous k := (smooth_partialY s hs).continuous.sub (continuous_const.mul hb.continuous)
  let μ := activeTimeMeasure d.T
  let ν := volume.restrict (Icc 0 d.L)
  let ξ := volume.restrict (Icc 0 Ly)
  let σ := activeRectMeasure d.T d.L Ly
  let Sset := ({P₁,P₂} : Set _)
  have s₁ : P₁ ∈ Sset := by simp [Sset]
  have s₂ : P₂ ∈ Sset := by simp [Sset]
  have init : P₁.law 0 = P₂.law 0 := ProbabilityMeasure.toMeasure_injective
    ((h₀ P₁ s₁).trans (h₀ P₂ s₂).symm)
  obtain ⟨q₀,_,hq₀,_,lo⟩ := positive_periodic_cylinder_bounds d.T d.L d.hL (C.jet 0)
    (C.continuous 0) C.positive (C.periodic 0)
  obtain ⟨B,hB,hQ⟩ := periodic_cylinder_abs_bound d.T d.L d.hL (C.jet 1) (C.continuous 1) (C.periodic 1)
  have compact_bound {L : ℝ} (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
      ∃ M, ∀ z ∈ Icc 0 d.T ×ˢ Icc 0 L, ‖F z‖ ≤ M :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨A,hA⟩ := compact_bound (L := d.L) _ d.smooth_a.continuous
  obtain ⟨A₁,hA₁⟩ := compact_bound (L := d.L) _ ((smooth_partialY d.a d.smooth_a).add d.smooth_a).continuous
  obtain ⟨S,hS⟩ := compact_bound (L := Ly) _ hs.continuous
  obtain ⟨K,hK⟩ := compact_bound (L := Ly) _ ck
  have eqMarg (R) (hR : R ∈ Sset) : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      priceMarginalDensity Ly R.p t x = q t x ∧ priceMarginalDensity Ly R.x t x = Q t x :=
    projected_marginal_eq_classical d hy hδ₁ ha₀ ha s b v hv hv' R p₀ (ip₀.integrable (by norm_num)) np₀ (h₀ R hR) hr
  have hm (R) (hR : R ∈ Sset) : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      q₀ ≤ priceMarginalDensity Ly R.p t x := by
    filter_upwards [eqMarg R hR,ae_restrict_mem measurableSet_Ioc] with t he ht
    exact he.mono (fun x hx => hx.1 ▸ (lo t ⟨ht.1.le,ht.2⟩ x).1)
  let j := fun R : PeriodicDensitySolution d.T d.L Ly d.a s b v => priceDensityCurrent Ly d.a v R.p R.x
  let k' := fun R : PeriodicDensitySolution d.T d.L Ly d.a s b v => factorDensityCurrent s b R.p R.y
  have currents (R) (hR : R ∈ Sset) : MemLp (j R) 2 σ ∧ MemLp (k' R) 2 σ := by
    have H : ∀ᵐ tx ∂activePriceMeasure d.T d.L, q₀ ≤ priceMarginalDensity Ly R.p tx.1 tx.2 ∧
        (∫ y in Icc 0 Ly, (R.p (tx.1,(tx.2,y))/priceMarginalDensity Ly R.p tx.1 tx.2)^2) ≤ P^2 := by
      have mR : AEStronglyMeasurable (fun z : ℝ × ℝ => priceMarginalDensity Ly R.p z.1 z.2)
          (activePriceMeasure d.T d.L) :=
        ((R.p_L2.comp_measurePreserving (measurePreserving_prodAssoc μ ν ξ)).aestronglyMeasurable).integral_prod_right'
      let e := measurePreserving_prodAssoc μ ν ξ
      have me := (R.p_L2.comp_measurePreserving e).aestronglyMeasurable
      have mm : AEStronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
          (R.p (z.1.1,(z.1.2,z.2))/priceMarginalDensity Ly R.p z.1.1 z.1.2)^2)
          ((activePriceMeasure d.T d.L).prod ξ) :=
        (me.aemeasurable.div mR.comp_fst.aemeasurable).aestronglyMeasurable.pow 2
      have ms := mm.integral_prod_right'
      let f := mR.aemeasurable.mk _
      let z := ms.aemeasurable.mk _
      have h : ∀ᵐ tx ∂activePriceMeasure d.T d.L, priceMarginalDensity Ly R.p tx.1 tx.2 = f tx ∧
          (∫ y in Icc 0 Ly, (R.p (tx.1,(tx.2,y))/priceMarginalDensity Ly R.p tx.1 tx.2)^2) = z tx :=
        mR.aemeasurable.ae_eq_mk.and ms.aemeasurable.ae_eq_mk
      have hmk : ∀ᵐ tx ∂activePriceMeasure d.T d.L, q₀ ≤ f tx ∧ z tx ≤ P^2 := by
        apply (Measure.ae_prod_iff_ae_ae
          ((measurableSet_le measurable_const mR.aemeasurable.measurable_mk).inter
            (measurableSet_le ms.aemeasurable.measurable_mk measurable_const))).2
        filter_upwards [hm R hR,eqMarg R hR,hcond R hR,Measure.ae_ae_of_ae_prod h] with t hl he hp hmk
        filter_upwards [hl,he,hp,hmk] with x hl he hp hmk
        change q₀ ≤ f (t,x) ∧ z (t,x) ≤ P^2
        refine ⟨hmk.1 ▸ hl,le_trans (le_of_eq hmk.2.symm) ?_⟩
        simpa only [he.1] using hp
      filter_upwards [hmk,h] with tx ht he
      exact ⟨he.1.symm ▸ ht.1,le_trans (le_of_eq he.2) ht.2⟩
    have hf := calibrated_flux_weak_H1_price d.hL hy hδ₁ hq₀ v hv hv' R.p R.x R.dx R.p_L2 R.x_L2 R.nonnegative H
    exact density_currents_memLp d.a s b v d.smooth_a hs hb.continuous R.p R.x R.y R.p_L2 R.y_L2 hf.1 hf.2.1
  let u := P₁.p-P₂.p
  let x := P₁.x-P₂.x
  let y := P₁.y-P₂.y
  obtain ⟨U,_,rU⟩ := exists_rectangle_representative d.hL hy u (P₁.p_L2.sub P₂.p_L2)
  obtain ⟨X,iX,rX⟩ := exists_rectangle_representative d.hL hy x (P₁.x_L2.sub P₂.x_L2)
  obtain ⟨Y,iY,rY⟩ := exists_rectangle_representative d.hL hy y (P₁.y_L2.sub P₂.y_L2)
  obtain ⟨J,iJ,rJ⟩ := exists_rectangle_representative d.hL hy (j P₁-j P₂) ((currents P₁ s₁).1.sub (currents P₂ s₂).1)
  obtain ⟨N,iN,rN⟩ := exists_rectangle_representative d.hL hy (k' P₁-k' P₂) ((currents P₁ s₁).2.sub (currents P₂ s₂).2)
  have he := forward_difference_zero_trace d.hL hy hδ₁ hq₀ d.a s b v d.smooth_a hs hb.continuous
    d.periodic_a hps hv hv' P₁ P₂ init hm
    (fun R hR => (currents R hR).1.integrable (by norm_num)) (fun R hR => (currents R hR).2.integrable (by norm_num))
  have heq := real_divergence_to_rectangle d.hL hy U J N _ _ _ rU rJ rN he
    (((currents P₁ s₁).1.sub (currents P₂ s₂).1).integrable (by norm_num))
    (((currents P₁ s₁).2.sub (currents P₂ s₂).2).integrable (by norm_num))
  have hgrad := real_gradients_to_rectangle d.hL hy U X Y _ _ _ rU rX rY
    (periodic_weak_derivative_sub _ _ _ _ P₁.dx P₂.dx) (periodic_weak_derivative_sub _ _ _ _ P₁.dy P₂.dy)
  let V := fun t => factorShape Ly (fun y => v (t,y))
  let S' := fun t => factorShape Ly (fun y => s (t,y))
  let K' := fun t => factorShape Ly (fun y => k (t,y))
  let π := fun (R : PeriodicDensitySolution d.T d.L Ly d.a s b v) t x =>
    realFibre Ly (fun y => R.p (t,(x,y))/q t x)
  let Z := fun (R : PeriodicDensitySolution d.T d.L Ly d.a s b v) t x =>
    realFibre Ly (fun y => R.x (t,(x,y)))
  let Yf := fun t z => realFibre Ly (fun r => y (t,(z,r)))
  have shapes : ∀ᵐ t ∂μ, (∀ᵐ y ∂fibreMeasure Ly, V t y = v (t,y)) ∧
      (∀ᵐ y ∂fibreMeasure Ly, S' t y = s (t,y)) ∧ (∀ᵐ y ∂fibreMeasure Ly, K' t y = k (t,y)) := by
    filter_upwards [hv',ae_restrict_mem measurableSet_Ioc] with t ht ht'
    rw [← restrict_Ioc_eq_restrict_Icc] at ht
    have vv : AEStronglyMeasurable (fun y => v (t,y)) (fibreMeasure Ly) :=
      (hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have bb := ht.mono (fun y h => (Real.norm_of_nonneg ((sub_pos.mpr hδ₁).le.trans h.1)).le.trans h.2)
    have hS' : ∀ᵐ y ∂fibreMeasure Ly, ‖s (t,y)‖ ≤ S := (ae_restrict_mem measurableSet_Ioc).mono
      (fun y h => hS (t,y) ⟨⟨ht'.1.le,ht'.2⟩,⟨h.1.le,h.2⟩⟩)
    have hK' : ∀ᵐ y ∂fibreMeasure Ly, ‖k (t,y)‖ ≤ K := (ae_restrict_mem measurableSet_Ioc).mono
      (fun y h => hK (t,y) ⟨⟨ht'.1.le,ht'.2⟩,⟨h.1.le,h.2⟩⟩)
    exact ⟨factorShape_rep (memLp_top_of_bound vv _ bb),
      factorShape_rep (memLp_top_of_bound (hs.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable _ hS'),
      factorShape_rep (memLp_top_of_bound (ck.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable _ hK')⟩
  have coefficients : ∀ᵐ t ∂μ, ∀ᵐ y ∂fibreMeasure Ly,
      V t y ∈ Icc (1-δ) (1+δ) ∧ η₀^2 ≤ S' t y ∧ |K' t y| ≤ K := by
    filter_upwards [shapes,hv',ae_restrict_mem measurableSet_Ioc] with t h hvb ht
    rw [← restrict_Ioc_eq_restrict_Icc] at hvb
    filter_upwards [h.1,h.2.1,h.2.2,hvb,ae_restrict_mem measurableSet_Ioc] with y h₁ h₂ h₃ hvb hyb
    rw [h₁,h₂,h₃]
    exact ⟨hvb,pow_le_pow_left₀ hη₀.le (lowη t ⟨ht.1.le,ht.2⟩ y ⟨hyb.1.le,hyb.2⟩) 2,
      hK (t,y) ⟨⟨ht.1.le,ht.2⟩,⟨hyb.1.le,hyb.2⟩⟩⟩
  have fibreData (R) (hR : R ∈ Sset) : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      IsDensity (π R t x) ∧ ‖π R t x‖ ≤ P ∧
      (∀ᵐ y ∂fibreMeasure Ly, π R t x y = R.p (t,(x,y))/q t x) ∧
      (∀ᵐ y ∂fibreMeasure Ly, Z R t x y = R.x (t,(x,y))) ∧
      (∫ y, Z R t x y ∂fibreMeasure Ly) = Q t x := by
    have nn : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ∀ᵐ y ∂fibreMeasure Ly, 0 ≤ R.p (t,(x,y)) := by
      simp only [fibreMeasure,restrict_Ioc_eq_restrict_Icc]
      exact (Measure.ae_ae_of_ae_prod R.nonnegative).mono (fun _ h => Measure.ae_ae_of_ae_prod h)
    filter_upwards [eqMarg R hR,hcond R hR,realFibre_aesec _ R.p_L2,realFibre_aesec _ R.x_L2,
      nn,ae_restrict_mem measurableSet_Ioc] with t eq hPN hp hg hn ht
    filter_upwards [eq,hPN,hp,hg,hn] with x eq hPN hp hg hn
    obtain ⟨hπ,eh,hnorm⟩ := conditional_realFibre hp hn (hq₀.trans_le (lo t ⟨ht.1.le,ht.2⟩ x).1)
      (by simpa only [priceMarginalDensity,integral_Icc_eq_integral_Ioc] using eq.1)
    have zz := realFibre_rep hg
    refine ⟨hπ,?_,eh,zz,?_⟩
    · have hnorm' : ‖π R t x‖^2 ≤ P^2 := by
        change ‖realFibre Ly (fun y => R.p (t,(x,y))/q t x)‖^2 ≤ P^2
        rw [hnorm]
        simpa only [fibreMeasure,restrict_Ioc_eq_restrict_Icc] using hPN
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hP (by norm_num : (2:ℕ) ≠ 0)).mp hnorm'
    · rw [integral_congr_ae zz]
      simpa only [priceMarginalDensity,integral_Icc_eq_integral_Ioc] using eq.2
  have bndZ : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ‖Z P₂ t x‖ ≤ g t := by
    filter_upwards [realFibre_aesec _ P₂.x_L2,hg'] with t hz hg
    filter_upwards [hz,hg] with x hz hg
    rw [← Real.sqrt_sq (norm_nonneg (Z P₂ t x)),show ‖Z P₂ t x‖^2 = _ from real_fibre_norm hz]
    simpa only [fibreMeasure,restrict_Ioc_eq_restrict_Icc] using hg
  let Xf := fun t x => Z P₁ t x-Z P₂ t x
  have sec : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      q₀ ≤ q t x ∧ |Q t x/q t x| ≤ B/q₀ ∧ a₀ ≤ a t x ∧ |a t x| ≤ A ∧ |a₁ t x| ≤ A₁ ∧
      IsDensity (π P₁ t x) ∧ IsDensity (π P₂ t x) ∧ ‖π P₁ t x‖ ≤ P ∧ ‖π P₂ t x‖ ≤ P ∧
      (∫ y, Xf t x y ∂fibreMeasure Ly) = 0 ∧ ‖Z P₂ t x‖ ≤ g t := by
    filter_upwards [fibreData P₁ s₁,fibreData P₂ s₂,bndZ,ae_restrict_mem measurableSet_Ioc] with t p₁ p₂ hz ht
    filter_upwards [p₁,p₂,hz,ae_restrict_mem measurableSet_Icc] with x p₁ p₂ hz hx
    have ht' : t ∈ Icc 0 d.T := ⟨ht.1.le,ht.2⟩
    have hlow := (lo t ht' x).1
    have hratio : |Q t x/q t x| ≤ B/q₀ := by
      rw [abs_div,abs_of_pos (hq₀.trans_le hlow)]
      exact (div_le_div_of_nonneg_right (hQ t ht' x) (hq₀.le.trans hlow)).trans (div_le_div_of_nonneg_left hB hq₀ hlow)
    refine ⟨hlow,hratio,ha t ht' x hx,hA (t,x) ⟨ht',hx⟩,hA₁ (t,x) ⟨ht',hx⟩,p₁.1,p₂.1,p₁.2.1,p₂.2.1,?_,hz⟩
    rw [integral_congr_ae (Lp.coeFn_sub _ _)]
    simp only [Pi.sub_apply]
    rw [integral_sub ((Lp.memLp (Z P₁ t x)).integrable (by norm_num))
      ((Lp.memLp (Z P₂ t x)).integrable (by norm_num)),p₁.2.2.2.2,p₂.2.2.2.2,sub_self]
  have rep : ∀ᵐ t ∂μ,
      let U' := fun x => q t x • π P₁ t x-q t x • π P₂ t x
      HasRealFibres (U t) U' ∧ HasRealFibres (X t) (Xf t) ∧ HasRealFibres (Y t) (Yf t) ∧
      HasRealFibres (J t) (fun x => priceCurrent (V t) (q t x) (Q t x) (a t x) (a₁ t x)
        (π P₁ t x) (π P₂ t x) (Xf t x) (Z P₂ t x)) ∧
      HasRealFibres (N t) (fun x => varianceMul (S' t) (Yf t x) + varianceMul (K' t) (U' x)) := by
    filter_upwards [rU,rX,rY,rJ,rN,shapes,fibreData P₁ s₁,fibreData P₂ s₂,
      eqMarg P₁ s₁,eqMarg P₂ s₂,realFibre_aesec _ (P₁.y_L2.sub P₂.y_L2),ae_restrict_mem measurableSet_Ioc]
      with t hU hX hY hJ hN sh f₁ f₂ eq₁ eq₂ hy' ht
    let U' := fun x => q t x • π P₁ t x-q t x • π P₂ t x
    have hq (x : ℝ) := hq₀.trans_le (lo t ⟨ht.1.le,ht.2⟩ x).1
    have eU : ∀ᵐ x' ∂ν, ∀ᵐ y' ∂fibreMeasure Ly, U' x' y' = u (t,(x',y')) := by
      filter_upwards [f₁,f₂] with z f₁ f₂
      filter_upwards [Lp.coeFn_sub (q t z • π P₁ t z) (q t z • π P₂ t z),
        Lp.coeFn_smul (q t z) (π P₁ t z),Lp.coeFn_smul (q t z) (π P₂ t z),f₁.2.2.1,f₂.2.2.1]
        with r e₁ e₂ e₃ h₁ h₂
      simp only [U',e₁,e₂,e₃,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h₁,h₂,u]
      rw [mul_div_cancel₀ _ (hq z).ne',mul_div_cancel₀ _ (hq z).ne']
    have eX : ∀ᵐ z ∂ν, ∀ᵐ r ∂fibreMeasure Ly, Xf t z r = x (t,(z,r)) := by
      filter_upwards [f₁,f₂] with z f₁ f₂
      filter_upwards [Lp.coeFn_sub (Z P₁ t z) (Z P₂ t z),f₁.2.2.2.1,f₂.2.2.2.1] with r h h₁ h₂
      change (Z P₁ t z-Z P₂ t z : Fibre Ly) r = _
      rw [h]
      simp only [Pi.sub_apply,h₁,h₂,x]
    have eY : ∀ᵐ z ∂ν, ∀ᵐ r ∂fibreMeasure Ly, Yf t z r = y (t,(z,r)) := hy'.mono (fun z h => realFibre_rep h)
    have transfer (f : ℝ × ℝ → Prop)
        (h : ∀ᵐ z ∂rectangleMeasure d.L Ly, f z) :
        ∀ᵐ x ∂ν, ∀ᵐ y ∂fibreMeasure Ly, f (x,y) := by
      simp only [fibreMeasure,restrict_Ioc_eq_restrict_Icc]
      exact Measure.ae_ae_of_ae_prod h
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact ((transfer _ hU).and eU).mono (fun _ h => (h.1.and h.2).mono (fun _ h => h.1.trans (congrArg Complex.ofReal h.2.symm)))
    · exact ((transfer _ hX).and eX).mono (fun _ h => (h.1.and h.2).mono (fun _ h => h.1.trans (congrArg Complex.ofReal h.2.symm)))
    · exact ((transfer _ hY).and eY).mono (fun _ h => (h.1.and h.2).mono (fun _ h => h.1.trans (congrArg Complex.ofReal h.2.symm)))
    · filter_upwards [transfer _ hJ,f₁,f₂,eq₁,eq₂] with z hJ f₁ f₂ eq₁ eq₂
      let A := fun (R : PeriodicDensitySolution d.T d.L Ly d.a s b v) => a t z •
        (tangent (V t) (π R t z) (Z R t z)+(Q t z/q t z) • flux (V t) (q t z) (q t z • π R t z)) +
          a₁ t z • flux (V t) (q t z) (q t z • π R t z)
      have e₁ := one_price_current_agrees d.a v P₁.p P₁.x t z _ _ (hq z) (V t) (π P₁ t z) (Z P₁ t z)
        sh.1 f₁.2.2.1 f₁.2.2.2.1 eq₁.1 eq₁.2
      have e₂ := one_price_current_agrees d.a v P₂.p P₂.x t z _ _ (hq z) (V t) (π P₂ t z) (Z P₂ t z)
        sh.1 f₂.2.2.1 f₂.2.2.2.1 eq₂.1 eq₂.2
      change ∀ᵐ r ∂fibreMeasure Ly, J t (z,r) = ((priceCurrent (V t) (q t z) (Q t z) (a t z) (a₁ t z)
        (π P₁ t z) (π P₂ t z) (Xf t z) (Z P₂ t z)) r : ℂ)
      rw [priceCurrent_eq_sub]
      change ∀ᵐ r ∂fibreMeasure Ly, J t (z,r) = (((A P₁-A P₂ : Fibre Ly) r) : ℂ)
      filter_upwards [hJ,e₁,e₂,Lp.coeFn_sub (A P₁) (A P₂)] with r hJ e₁ e₂ h
      rw [hJ,h]
      change (↑(j P₁ (t,(z,r))-j P₂ (t,(z,r))) : ℂ) = ↑((A P₁) r-(A P₂) r)
      change (A P₁) r = _ at e₁
      change (A P₂) r = _ at e₂
      rw [e₁,e₂]
    · filter_upwards [transfer _ hN,eY,eU] with z hN eY eU
      have e₁ : varianceMul (S' t) (Yf t z) =ᵐ[fibreMeasure Ly] fun r => S' t r*Yf t z r :=
        (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _
      have e₂ : varianceMul (K' t) (U' z) =ᵐ[fibreMeasure Ly] fun r => K' t r*U' z r :=
        (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _
      filter_upwards [hN,eY,eU,sh.2.1,sh.2.2,e₁,e₂,Lp.coeFn_add
        (varianceMul (S' t) (Yf t z)) (varianceMul (K' t) (U' z))] with r hN eY eU sh₁ sh₂ e₁ e₂ h
      rw [hN,h]
      simp only [Pi.add_apply,Pi.sub_apply,e₁,e₂,sh₁,sh₂,eY,eU,k',factorDensityCurrent,k,y,u]
      push_cast
      ring
  obtain ⟨E,c,C',hc',hC',hAC,hE,hzero,hUzero⟩ := uniqueness_of_calibrated_divergence
    d.hT d.hL hy hδ hδ₁ hq₀ ha₀ (sq_pos_of_pos hη₀) hc U X Y J N V S' K'
    q Q a a₁ (π P₁) (π P₂) Xf Yf (Z P₂) g hg iX iY iJ iN coefficients sec rep hgrad heq
  apply density_and_law_equality_of_zero_difference d.hT d.hL hy _ _
    P₁.p_L2.aestronglyMeasurable P₂.p_L2.aestronglyMeasurable _ _
    P₁.narrow P₂.narrow (P₁.occupation.and P₂.occupation) U hUzero
  filter_upwards [rU] with t h
  exact (show ae ((cellMeasure d.L).prod (cellMeasure Ly)) ≤ ae (rectangleMeasure d.L Ly) by
    rw [normalized_rectangle_measure]; exact Measure.ae_smul_measure_le _) h

/-- A positive smooth scalar extension that agrees with the original
coefficient everywhere it satisfies the book's ellipticity bound. -/
def positivePriceExtension (a₀ : ℝ) (a : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let χ := Real.smoothTransition (2*a z/a₀-1)
  (1-χ)*(a₀/2)+χ*a z

theorem positivePriceExtension_eq {a₀ : ℝ} (ha₀ : 0 < a₀) (a : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hz : a₀ ≤ a z) : positivePriceExtension a₀ a z = a z := by
  have hh : 1 ≤ 2*a z/a₀-1 := by
    have h := (le_div_iff₀ ha₀).2 (show 2*a₀ ≤ 2*a z by linarith)
    linarith
  simp [positivePriceExtension,Real.smoothTransition.one_of_one_le hh]

theorem positivePriceExtension_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (a : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    0 < positivePriceExtension a₀ a z := by
  by_cases h : a z ≤ a₀/2
  · have hh : 2*a z/a₀-1 ≤ 0 := by
      have hh := (div_le_iff₀ ha₀).2 (show 2*a z ≤ 1*a₀ by linarith)
      linarith
    simp [positivePriceExtension,Real.smoothTransition.zero_of_nonpos hh,ha₀]
  · let χ := Real.smoothTransition (2*a z/a₀-1)
    have hc₀ : 0 ≤ χ := Real.smoothTransition.nonneg _
    have hc₁ : χ ≤ 1 := Real.smoothTransition.le_one _
    change 0 < (1-χ)*(a₀/2)+χ*a z
    have hb := mul_le_mul_of_nonneg_left (le_of_not_ge h) hc₀
    linarith

/-- Scalar initial data with positivity of the price coefficient required
only on the closed physical cylinder. -/
def scalarInputOnCylinder (T L a₀ : ℝ) (hT : 0 < T) (hL : 0 < L) (ha₀ : 0 < a₀)
    (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (per : ∀ t, Function.Periodic (fun x => a (t,x)) L) (r : ℝ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hrp : Function.Periodic r L) (hr₀ : ∀ x, 0 < r x)
    (m : (∫ x in Icc 0 L, r x) = 1) : SmoothPeriodicScalarInput where
  T := T
  hT := hT
  L := L
  hL := hL
  a := positivePriceExtension a₀ a
  smooth_a := by
    have hχ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Real.smoothTransition (2*a z/a₀-1)) :=
      Real.smoothTransition.contDiff.comp (((contDiff_const.mul ha).div_const a₀).sub contDiff_const)
    exact ((contDiff_const.sub hχ).mul contDiff_const).add (hχ.mul ha)
  positive_a := positivePriceExtension_pos ha₀ a
  periodic_a := fun t x => congrArg
    (fun s => let χ := Real.smoothTransition (2*s/a₀-1); (1-χ)*(a₀/2)+χ*s) (per t x)
  r := r
  smooth_r := hr
  positive_r := hr₀
  periodic_r := hrp
  mass_r := m

private def solutionWithCoefficients {T Lx Ly : ℝ} {a A s S b B v : ℝ × ℝ → ℝ}
    (P : PeriodicDensitySolution T Lx Ly a s b v)
    (ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, A (t,x) = a (t,x))
    (hs : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 Ly, S (t,y) = s (t,y))
    (hb : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 Ly, B (t,y) = b (t,y)) :
    PeriodicDensitySolution T Lx Ly A S B v where
  p := P.p
  x := P.x
  y := P.y
  law := P.law
  p_L2 := P.p_L2
  x_L2 := P.x_L2
  y_L2 := P.y_L2
  dx := P.dx
  dy := P.dy
  nonnegative := P.nonnegative
  narrow := P.narrow
  occupation := P.occupation
  forward := by
    intro φ hφ hp β hβ
    apply Eq.trans _ (P.forward φ hφ hp β hβ)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    congr 1
    congr 1
    apply integral_congr_ae
    filter_upwards [rectangleMeasure_ae_mem Lx Ly] with z hz
    rw [ha t ⟨ht.1.le,ht.2⟩ z.1 hz.1,hs t ⟨ht.1.le,ht.2⟩ z.2 hz.2,
      hb t ⟨ht.1.le,ht.2⟩ z.2 hz.2]

private def solutionWithPriceCoefficient {T Lx Ly : ℝ} {a A s b v : ℝ × ℝ → ℝ}
    (P : PeriodicDensitySolution T Lx Ly a s b v)
    (ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, A (t,x) = a (t,x)) :
    PeriodicDensitySolution T Lx Ly A s b v :=
  solutionWithCoefficients P ha (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- Proposition 15.7 with ellipticity required on the physical cylinder.
The scalar extension only serves to construct the solution of Lemma 13.4. -/
theorem proposition157_on_cylinder {T Lx Ly δ P a₀ η₀ : ℝ}
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hP : 0 ≤ P) (ha₀ : 0 < a₀) (hη₀ : 0 < η₀)
    (hc : 0 < (1-δ)/(1+δ)-(1+δ)*δ*P*Real.sqrt Ly/(1-δ)^2)
    (a η b v : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hη : ContDiff ℝ ∞ η) (hb : ContDiff ℝ ∞ b)
    (pera : ∀ t, Function.Periodic (fun x => a (t,x)) Lx)
    (perη : ∀ t, Function.Periodic (fun y => η (t,y)) Ly)
    (lowA : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, a₀ ≤ a (t,x))
    (lowη : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 Ly, η₀ ≤ η (t,y))
    (hv : Measurable v) (hv' : ∀ᵐ t ∂activeTimeMeasure T,
      ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (P₁ P₂ : PeriodicDensitySolution T Lx Ly a (fun z => η z^2) b v)
    (p₀ : ℝ × ℝ → ℝ) (ip₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (np₀ : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ p₀ z)
    (h₀ : ∀ S ∈ ({P₁,P₂} : Set _), (S.law 0 : Measure _) = ((rectangleMeasure Lx Ly).withDensity
      (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly))
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : Function.Periodic r Lx) (hr₀ : ∀ x, 0 < r x)
    (mr : (∫ x in Icc 0 Lx, r x) = 1)
    (hrm : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), (∫ y in Icc 0 Ly, p₀ (x,y)) = r x)
    (hcond : let d := scalarInputOnCylinder T Lx a₀ hT hx ha₀ a ha pera r hr hrp hr₀ mr
      ∀ S ∈ ({P₁,P₂} : Set _), ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
        (∫ y in Icc 0 Ly, (S.p (t,(x,y))/d.classicalDensity.jet 0 (t,x))^2) ≤ P^2)
    (g : ℝ → ℝ) (hg : MemLp g 2 (activeTimeMeasure T))
    (hg' : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      Real.sqrt (∫ y in Icc 0 Ly, (P₂.x (t,(x,y)))^2) ≤ g t) :
    P₁.p =ᵐ[activeRectMeasure T Lx Ly] P₂.p ∧ EqOn P₁.law P₂.law (Icc 0 T) := by
  let d := scalarInputOnCylinder T Lx a₀ hT hx ha₀ a ha pera r hr hrp hr₀ mr
  have hA (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ Icc 0 Lx) : d.a (t,x) = a (t,x) :=
    positivePriceExtension_eq ha₀ a _ (lowA t ht x hx)
  let R₁ := solutionWithPriceCoefficient P₁ hA
  let R₂ := solutionWithPriceCoefficient P₂ hA
  have hlow : ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc 0 d.L, a₀ ≤ d.a (t,x) :=
    fun t ht x hx => (hA t ht x hx).symm ▸ lowA t ht x hx
  have hin (R) (hh : R ∈ ({R₁,R₂} : Set _)) : R = R₁ ∨ R = R₂ := by simpa using hh
  refine proposition157 d hy hδ hδ₁ hP ha₀ hη₀ hc hlow η b v hη hb perη lowη hv hv' R₁ R₂
    p₀ ip₀ np₀ ?_ hrm ?_ g hg hg'
  · intro R hh
    rcases hin R hh with rfl | rfl
    · exact h₀ P₁ (by simp)
    · exact h₀ P₂ (by simp)
  · intro R hh
    rcases hin R hh with rfl | rfl
    · exact hcond P₁ (by simp)
    · exact hcond P₂ (by simp)

/-- Proposition 15.7 with just the original closed-cylinder smoothness.
The scalar comparison density is constructed from the prescribed initial
marginal and uses the original price coefficient on the entire cylinder. -/
theorem _root_.DufetelleMath.MathematicalFinance.regular_common_marginal_uniqueness {T Lx Ly δ P a₀ η₀ : ℝ}
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hP : 0 ≤ P) (ha₀ : 0 < a₀) (hη₀ : 0 < η₀)
    (hc : 0 < (1-δ)/(1+δ)-(1+δ)*δ*P*Real.sqrt Ly/(1-δ)^2)
    (a η b v : ℝ × ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ univ)) (hη : ContDiffOn ℝ ∞ η (Icc 0 T ×ˢ univ))
    (hb : ContDiffOn ℝ ∞ b (Icc 0 T ×ˢ univ))
    (pera : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => a (t,x)) Lx)
    (perη : ∀ t ∈ Icc 0 T, Function.Periodic (fun y => η (t,y)) Ly)
    (perb : ∀ t ∈ Icc 0 T, Function.Periodic (fun y => b (t,y)) Ly)
    (lowA : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, a₀ ≤ a (t,x))
    (lowη : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 Ly, η₀ ≤ η (t,y))
    (hv : Measurable v) (hv' : ∀ᵐ t ∂activeTimeMeasure T,
      ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : Function.Periodic r Lx) (hr₀ : ∀ x, 0 < r x)
    (mr : (∫ x in Icc 0 Lx, r x) = 1) :
    ∃ G : SmoothPeriodicScalarInput,
      G.T = T ∧ G.L = Lx ∧ G.r = r ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Lx, G.a (t,x) = a (t,x)) ∧
      ∀ (P₁ P₂ : PeriodicDensitySolution T Lx Ly a (fun z => η z^2) b v)
        (p₀ : ℝ × ℝ → ℝ) (ip₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
        (np₀ : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ p₀ z)
        (h₀ : ∀ S ∈ ({P₁,P₂} : Set _), (S.law 0 : Measure _) = ((rectangleMeasure Lx Ly).withDensity
          (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly))
        (hrm : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), (∫ y in Icc 0 Ly, p₀ (x,y)) = r x)
        (hcond : ∀ S ∈ ({P₁,P₂} : Set _), ∀ᵐ t ∂activeTimeMeasure T,
          ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
            (∫ y in Icc 0 Ly, (S.p (t,(x,y))/G.classicalDensity.jet 0 (t,x))^2) ≤ P^2)
        (g : ℝ → ℝ) (hg : MemLp g 2 (activeTimeMeasure T))
        (hg' : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
          Real.sqrt (∫ y in Icc 0 Ly, (P₂.x (t,(x,y)))^2) ≤ g t),
        (∀ S ∈ ({P₁,P₂} : Set _), ∀ᵐ t ∂activeTimeMeasure T,
          ∀ᵐ x ∂volume.restrict (Icc 0 Lx), priceMarginalDensity Ly S.p t x = G.classicalDensity.jet 0 (t,x)) ∧
        P₁.p =ᵐ[activeRectMeasure T Lx Ly] P₂.p ∧ EqOn P₁.law P₂.law (Icc 0 T) := by
  obtain ⟨A,hA,hpA,heA⟩ := exists_smooth_periodic_cylinder_extension hT hx ha pera
  obtain ⟨E,hE,hpE,heE⟩ := exists_smooth_periodic_cylinder_extension hT hy hη perη
  obtain ⟨B,hB,_,heB⟩ := exists_smooth_periodic_cylinder_extension hT hy hb perb
  let G := scalarInputOnCylinder T Lx a₀ hT hx ha₀ A hA hpA r hr hrp hr₀ mr
  have haEq (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : A (t,x) = a (t,x) :=
    heA ⟨ht,mem_univ _⟩
  have heEq (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) : E (t,y) = η (t,y) :=
    heE ⟨ht,mem_univ _⟩
  have hbEq (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) : B (t,y) = b (t,y) :=
    heB ⟨ht,mem_univ _⟩
  have hAl (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx' : x ∈ Icc 0 Lx) : a₀ ≤ A (t,x) :=
    (haEq t ht x).symm ▸ lowA t ht x hx'
  refine ⟨G,rfl,rfl,rfl,fun t ht x hx' =>
    (positivePriceExtension_eq ha₀ A (t,x) (hAl t ht x hx')).trans (haEq t ht x),?_⟩
  intro P₁ P₂ p₀ ip₀ np₀ h₀ hrm hcond g hg hg'
  let lift (S : PeriodicDensitySolution T Lx Ly a (fun z => η z^2) b v) :
      PeriodicDensitySolution T Lx Ly A (fun z => E z^2) B v :=
    solutionWithCoefficients S (fun t ht x _ => haEq t ht x)
      (fun t ht y _ => congrArg (· ^ (2 : ℕ)) (heEq t ht y)) (fun t ht y _ => hbEq t ht y)
  have hl (S) (hs : S ∈ ({lift P₁,lift P₂} : Set _)) : S = lift P₁ ∨ S = lift P₂ := by simpa using hs
  have hi (S : PeriodicDensitySolution T Lx Ly A (fun z => E z^2) B v)
      (hs : S ∈ ({lift P₁,lift P₂} : Set _)) :
      (S.law 0 : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly) := by
    rcases hl S hs with rfl | rfl
    · exact h₀ P₁ (by simp)
    · exact h₀ P₂ (by simp)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx' : x ∈ Icc 0 Lx) :
      G.a (t,x) = A (t,x) := positivePriceExtension_eq ha₀ A (t,x) (hAl t ht x hx')
  refine ⟨?_,?_⟩
  · intro S hs
    let S' := solutionWithPriceCoefficient (lift S) he
    have H := projected_marginal_eq_classical G hy hδ₁ ha₀
      (fun t ht x hx' => (he t ht x hx').symm ▸ hAl t ht x hx')
      (fun z => E z^2) B v hv hv' S' p₀ (ip₀.integrable (by norm_num)) np₀ (h₀ S hs) hrm
    exact H.mono (fun _ ht => ht.mono (fun _ hx => hx.1))
  · refine proposition157_on_cylinder hT hx hy hδ hδ₁ hP ha₀ hη₀ hc A E B v hA hE hB hpA hpE hAl
      (fun t ht y hy' => (heEq t ht y).symm ▸ lowη t ht y hy') hv hv' (lift P₁) (lift P₂)
      p₀ ip₀ np₀ hi r hr hrp hr₀ mr hrm ?_ g hg hg'
    dsimp only
    intro S hs
    rcases hl S hs with rfl | rfl
    · exact hcond P₁ (by simp)
    · exact hcond P₂ (by simp)

end LSV.CommonMarginal
