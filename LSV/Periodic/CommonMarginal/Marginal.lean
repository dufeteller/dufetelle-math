/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157PeriodicFlux
import LSV.ScalarSDEPathFields
import LSV.ScalarConstructedClassicalDensity

/-! Projection of the distributional equation (15.18) onto the price circle. -/

open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace LSV.CommonMarginal

def priceMarginalDensity (Ly : ℝ) (p : ℝ × (ℝ × ℝ) → ℝ) (t x : ℝ) :=
  ∫ y in Icc 0 Ly, p (t,(x,y))

def calibratedDensityFlux (Ly : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (t : ℝ) (z : ℝ × ℝ) :=
  v (t,z.2)*p (t,z) / ((∫ y in Icc 0 Ly, v (t,y)*p (t,(z.1,y))) / priceMarginalDensity Ly p t z.1)

/-- The time-interior distributional tests of (15.18), with twice the generator
to retain the book's factors of one half. Initial traces are handled separately. -/
def TestsForwardDensity (T Lx Ly : ℝ) (a s b v : ℝ × ℝ → ℝ) (p : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → PeriodicXY φ Lx Ly →
    ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
    (∫ t, deriv (β : ℝ → ℝ) t*(∫ z, p (t,z)*φ z ∂rectangleMeasure Lx Ly) +
      (β t/2)*(∫ z, calibratedDensityFlux Ly v p t z*a (t,z.1)*
          (partialX (partialX φ) z-partialX φ z) +
          p (t,z)*(s (t,z.2)*partialY (partialY φ) z+2*b (t,z.2)*partialY φ z)
        ∂rectangleMeasure Lx Ly) ∂activeTimeMeasure T) = 0

theorem marginal_test_pair {Lx Ly : ℝ} (p : ℝ × ℝ → ℝ) (h : ℝ → ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly)) (hh : Continuous h) :
    (∫ z, p z*h z.1 ∂rectangleMeasure Lx Ly) =
      ∫ x in Icc 0 Lx, (∫ y in Icc 0 Ly, p (x,y))*h x := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Lx) hh.continuousOn
  have hi := hp.mul_bdd (hh.comp continuous_fst).aestronglyMeasurable
    ((rectangleMeasure_ae_mem Lx Ly).mono (fun z hz => hC z.1 hz.1))
  change Integrable (fun z => p z*h z.1) (rectangleMeasure Lx Ly) at hi
  rw [rectangleMeasure,integral_prod _ hi]
  simp_rw [integral_mul_const]

/-- At each time the normalized nonlinear flux is bounded by the density,
including on sections where the marginal vanishes. -/
theorem calibrated_flux_integrable {Lx Ly m V : ℝ} (hm : 0 < m)
    (v : ℝ → ℝ) (hv : Measurable v) (hb : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v y ∈ Icc m V)
    (p : ℝ × ℝ → ℝ) (hp : Integrable p (rectangleMeasure Lx Ly))
    (hn : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ p z) :
    let q := fun x => ∫ y in Icc 0 Ly, p (x,y)
    let A := fun x => ∫ y in Icc 0 Ly, v y*p (x,y)
    Integrable (fun z => v z.2*p z/(A z.1/q z.1)) (rectangleMeasure Lx Ly) := by
  intro q A
  have hy : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), ‖v y‖ ≤ V := hb.mono (fun y hy => by
    rw [Real.norm_eq_abs,abs_of_pos (hm.trans_le hy.1)]; exact hy.2)
  have hc : ∀ᵐ z ∂rectangleMeasure Lx Ly, ‖v z.2‖ ≤ V := Measure.quasiMeasurePreserving_snd.ae hy
  have hi : Integrable (fun z => v z.2*p z) (rectangleMeasure Lx Ly) :=
    hp.bdd_mul (hv.comp measurable_snd).aestronglyMeasurable hc
  have low : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), 0 ≤ q x ∧ m*q x ≤ A x := by
    filter_upwards [hp.prod_right_ae,hi.prod_right_ae,Measure.ae_ae_of_ae_prod hn] with x hp hi hn
    refine ⟨integral_nonneg_of_ae hn,?_⟩
    have hh := integral_mono_ae (hp.const_mul m) hi (by
      filter_upwards [hn,hb] with y hn hv using mul_le_mul_of_nonneg_right hv.1 hn)
    rwa [integral_const_mul] at hh
  have hM : AEStronglyMeasurable (fun z : ℝ × ℝ => A z.1/q z.1) (rectangleMeasure Lx Ly) :=
    (hi.aestronglyMeasurable.integral_prod_right'.aemeasurable.div hp.aestronglyMeasurable.integral_prod_right'.aemeasurable).aestronglyMeasurable.comp_fst
  apply (hi.norm.const_mul m⁻¹).mono' (hi.aestronglyMeasurable.aemeasurable.div hM.aemeasurable).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae low] with z hz
  change ‖v z.2*p z/(A z.1/q z.1)‖ ≤ m⁻¹ * ‖v z.2*p z‖
  by_cases he : q z.1 = 0
  · rw [he,div_zero,div_zero,norm_zero]
    positivity
  have hq := lt_of_le_of_ne hz.1 (Ne.symm he)
  have hM := (le_div_iff₀ hq).mpr hz.2
  rw [norm_div,Real.norm_eq_abs (A z.1/q z.1),abs_of_pos (hm.trans_le hM),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hM) (norm_nonneg _)

/-- Testing an arbitrary solution of (15.18) with price tests gives the scalar
circle equation, before identifying the marginal with the smooth solution. -/
theorem scalar_marginal_from_forward {T Lx Ly m V : ℝ} (hm : 0 < m)
    (a s b v : ℝ × ℝ → ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Continuous a) (hv : Measurable v)
    (hb : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc m V)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w)
    (hw : TestsForwardDensity T Lx Ly a s b v p) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Function.Periodic ψ Lx → ∀ β : scalarCompactTests,
      tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
      (∫ t, deriv (β : ℝ → ℝ) t*(∫ x in Icc 0 Lx, priceMarginalDensity Ly p t x*ψ x) +
        β t/2*(∫ x in Icc 0 Lx, priceMarginalDensity Ly p t x*
          (a (t,x)*(deriv (deriv ψ) x-deriv ψ x))) ∂activeTimeMeasure T) = 0 := by
  intro ψ hψ hper β hs
  let φ := fun z : ℝ × ℝ => ψ z.1
  have hφ : ContDiff ℝ ∞ φ := hψ.comp contDiff_fst
  have per : PeriodicXY φ Lx Ly := ⟨fun _ => hper,fun _ _ => rfl⟩
  have dx (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      partialX (fun z => f z.1) = fun z => deriv f z.1 := by
    funext z
    exact (smooth_slice_derivative_x _ (hf.comp contDiff_fst) z.1 z.2).deriv.symm
  have dy (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      partialY (fun z => f z.1) = fun _ => 0 := by
    funext z
    have hh := smooth_slice_derivative_y _ (hf.comp contDiff_fst) z.1 z.2
    exact hh.unique (hasDerivAt_const z.2 (f z.1))
  have qeq := hw φ hφ per β hs
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  simp only [φ,dx ψ hψ,dx _ hψ',dy ψ hψ,dy (fun _ => 0) contDiff_const,
    mul_zero,add_zero] at qeq
  apply Eq.trans _ qeq
  apply integral_congr_ae
  filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hn,hb] with t hp hn hb
  have hvt : Measurable (fun y => v (t,y)) := hv.comp (measurable_const.prodMk measurable_id)
  have hi := calibrated_flux_integrable hm _ hvt hb (fun z => p (t,z)) hp hn
  change Integrable (calibratedDensityFlux Ly v p t) (rectangleMeasure Lx Ly) at hi
  let H := fun x => a (t,x)*(deriv (deriv ψ) x-deriv ψ x)
  have hH : Continuous H := (ha.comp (continuous_const.prodMk continuous_id)).mul
    ((hψ'.continuous_deriv (by simp)).sub hψ'.continuous)
  have hmass : ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      (∫ y in Icc 0 Ly, calibratedDensityFlux Ly v p t (x,y)) = priceMarginalDensity Ly p t x := by
    filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hn] with x hp hn
    rw [integral_Icc_eq_integral_Ioc]
    rw [← restrict_Ioc_eq_restrict_Icc] at hp hn hb
    simpa only [calibratedDensityFlux,priceMarginalDensity,integral_Icc_eq_integral_Ioc,fibreMeasure] using
      integral_calibrated_flux hm (fun y => p (t,(x,y))) (fun y => v (t,y)) hp hn hvt hb
  have hF := marginal_test_pair _ H hi hH
  rw [integral_congr_ae (hmass.mono (fun x he => congrArg (· * H x) he))] at hF
  have hψeq := marginal_test_pair _ ψ hp hψ.continuous
  change _ = ∫ x in Icc 0 Lx, priceMarginalDensity Ly p t x*ψ x at hψeq
  simp only [mul_assoc] at hF ⊢
  rw [hψeq]
  dsimp only [H] at hF
  rw [hF]

private theorem integrable_rectangle_weight {Lx Ly : ℝ} {w h : ℝ × ℝ → ℝ}
    (hw : Integrable w (rectangleMeasure Lx Ly)) (hh : Continuous h) :
    Integrable (fun z => w z*h z) (rectangleMeasure Lx Ly) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (Icc 0 Lx) ×ˢ (Icc 0 Ly)) hh.continuousOn
  exact hw.mul_bdd hh.aestronglyMeasurable ((rectangleMeasure_ae_mem Lx Ly).mono hC)

/-- On the physical rectangle, the generator in (15.18) paired with a test
equals the negative pairing of the two first-order currents in (15.25).
The two periodic weak derivatives are used on their respective slices. -/
theorem forward_generator_divergence {Lx Ly : ℝ} (p F D Y φ : ℝ × ℝ → ℝ)
    (a s b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hs : ContDiff ℝ ∞ s) (hb : Continuous b)
    (hpa : a Lx = a 0) (hps : s Ly = s 0) (hφ : ContDiff ℝ ∞ φ) (hper : PeriodicXY φ Lx Ly)
    (hp : Integrable p (rectangleMeasure Lx Ly)) (hF : Integrable F (rectangleMeasure Lx Ly))
    (hD : Integrable D (rectangleMeasure Lx Ly)) (hY : Integrable Y (rectangleMeasure Lx Ly))
    (hwx : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), HasPeriodicIntervalWeakDerivative Lx
      (fun x => F (x,y)) (fun x => D (x,y)))
    (hwy : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), HasPeriodicIntervalWeakDerivative Ly
      (fun y => p (x,y)) (fun y => Y (x,y))) :
    (∫ z, F z*a z.1*(partialX (partialX φ) z-partialX φ z) +
      p z*(s z.2*partialY (partialY φ) z+2*b z.2*partialY φ z) ∂rectangleMeasure Lx Ly) =
    -(∫ z, (a z.1*D z+(deriv a z.1+a z.1)*F z)*partialX φ z +
      (s z.2*Y z+(deriv s z.2-2*b z.2)*p z)*partialY φ z ∂rectangleMeasure Lx Ly) := by
  let μ := rectangleMeasure Lx Ly
  let U := fun z : ℝ × ℝ => F z*a z.1*(partialX (partialX φ) z-partialX φ z)
  let V := fun z : ℝ × ℝ => p z*(s z.2*partialY (partialY φ) z+2*b z.2*partialY φ z)
  let J := fun z : ℝ × ℝ => (a z.1*D z+(deriv a z.1+a z.1)*F z)*partialX φ z
  let K := fun z : ℝ × ℝ => (s z.2*Y z+(deriv s z.2-2*b z.2)*p z)*partialY φ z
  have cx := smooth_partialX φ hφ
  have cy := smooth_partialY φ hφ
  have cxx := (smooth_partialX _ cx).continuous
  have cyy := (smooth_partialY _ cy).continuous
  have da := ha.continuous_deriv (by simp)
  have ds := hs.continuous_deriv (by simp)
  have iU : Integrable U μ := by
    simp only [U,mul_assoc]
    exact integrable_rectangle_weight hF
      ((ha.continuous.comp continuous_fst).mul (cxx.sub cx.continuous))
  have iV : Integrable V μ := integrable_rectangle_weight hp
    (((hs.continuous.comp continuous_snd).mul cyy).add
      ((continuous_const.mul (hb.comp continuous_snd)).mul cy.continuous))
  have iJ : Integrable J μ := by
    apply integrable_rectangle_weight _ cx.continuous
    simp only [mul_comm (a _) (D _),mul_comm (_ + _) (F _)]
    exact (integrable_rectangle_weight hD (ha.continuous.comp continuous_fst)).add
      (integrable_rectangle_weight hF ((da.add ha.continuous).comp continuous_fst))
  have iK : Integrable K μ := by
    apply integrable_rectangle_weight _ cy.continuous
    simp only [mul_comm (s _) (Y _),mul_comm (_ - _) (p _)]
    exact (integrable_rectangle_weight hY (hs.continuous.comp continuous_snd)).add
      (integrable_rectangle_weight hp ((ds.sub (continuous_const.mul hb)).comp continuous_snd))
  have xpair : (∫ z, U z ∂μ) = -(∫ z, J z ∂μ) := by
    dsimp only [μ,rectangleMeasure]
    rw [integral_prod_symm _ iU,integral_prod_symm _ iJ,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hwx] with y hw
    have d1 : deriv (fun x => φ (x,y)) = fun x => partialX φ (x,y) :=
      funext (fun x => (smooth_slice_derivative_x _ hφ x y).deriv)
    have d2 : deriv (fun x => partialX φ (x,y)) = fun x => partialX (partialX φ) (x,y) :=
      funext (fun x => (smooth_slice_derivative_x _ cx x y).deriv)
    have h := periodic_divergence_pairing _ _ a (-a) (fun x => φ (x,y)) hw ha ha.continuous.neg
      (hφ.comp (contDiff_id.prodMk contDiff_const)) hpa (by
        rw [d1]; simpa using (periodicXY_partialX _ _ _ hφ hper).1 y 0)
    rw [d1,d2] at h
    simpa only [U,J,Pi.neg_apply,sub_neg_eq_add,mul_sub,neg_mul,← sub_eq_add_neg,mul_assoc] using h
  have ypair : (∫ z, V z ∂μ) = -(∫ z, K z ∂μ) := by
    dsimp only [μ,rectangleMeasure]
    rw [integral_prod _ iV,integral_prod _ iK,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hwy] with x hw
    have d1 : deriv (fun y => φ (x,y)) = fun y => partialY φ (x,y) :=
      funext (fun y => (smooth_slice_derivative_y _ hφ x y).deriv)
    have d2 : deriv (fun y => partialY φ (x,y)) = fun y => partialY (partialY φ) (x,y) :=
      funext (fun y => (smooth_slice_derivative_y _ cy x y).deriv)
    have h := periodic_divergence_pairing _ _ s (fun y => 2*b y) (fun y => φ (x,y)) hw hs
      (continuous_const.mul hb) (hφ.comp (contDiff_const.prodMk contDiff_id)) hps (by
        rw [d1]; simpa using (periodicXY_partialY _ _ _ hφ hper).2 x 0)
    simpa only [d1,d2,V,K] using h
  change (∫ z, U z+V z ∂μ) = -(∫ z, J z+K z ∂μ)
  rw [integral_add iU iV,integral_add iJ iK,xpair,ypair]
  ring

/-- The derivative in (15.23) evaluated using the given density's own marginal
and its own conditional moment. Here G is the weak price derivative of p. -/
def calibratedPriceDerivative (Ly : ℝ) (v Q : ℝ × ℝ → ℝ)
    (p G : ℝ × (ℝ × ℝ) → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  let q := priceMarginalDensity Ly p t z.1
  let M := (∫ y in Icc 0 Ly, v (t,y)*p (t,(z.1,y))) / q
  let B := ∫ y in Icc 0 Ly, v (t,y)*G (t,(z.1,y))
  (v (t,z.2)*G (t,z) - B*(v (t,z.2)*(p (t,z)/q)/M))/M +
    Q (t,z.1)/q * calibratedDensityFlux Ly v p t z

/-- Multiplication of a conditional density by an integrable spatial weight
is integrable on the full rectangle, even for an unbounded weight. -/
private theorem conditional_weight_integrable {Lx Ly : ℝ} (F : ℝ × ℝ → ℝ) (q k : ℝ → ℝ)
    (hF : Integrable F (rectangleMeasure Lx Ly)) (hn : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ F z)
    (hq : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), (∫ y in Icc 0 Ly, F (x,y)) = q x ∧ 0 < q x)
    (hk : IntegrableOn k (Icc 0 Lx)) :
    Integrable (fun z => (k z.1/q z.1)*F z) (rectangleMeasure Lx Ly) := by
  have mq := hF.aestronglyMeasurable.integral_prod_right'.congr (hq.mono (fun _ h => h.1))
  have mk := (hk.aestronglyMeasurable.aemeasurable.div mq.aemeasurable).aestronglyMeasurable
  apply (integrable_prod_iff (mk.comp_fst.mul hF.aestronglyMeasurable)).2
  constructor
  · exact hF.prod_right_ae.mono (fun x hx => hx.const_mul (k x/q x))
  · apply hk.norm.congr
    filter_upwards [hq,Measure.ae_ae_of_ae_prod hn] with x hx hn
    change ‖k x‖ = ∫ y in Icc 0 Ly, ‖(k x/q x)*F (x,y)‖
    simp_rw [norm_mul,integral_const_mul]
    have he := integral_congr_ae (hn.mono (fun y hy => Real.norm_of_nonneg hy))
    rw [he,hx.1,norm_div,Real.norm_of_nonneg hx.2.le,div_mul_cancel₀ _ hx.2.ne']

/-- The weak price derivative of the calibrated flux is integrable on each
rectangle section from L¹ derivatives alone. -/
theorem calibrated_price_derivative_integrable {Lx Ly m V : ℝ} (hm : 0 < m)
    (v Q : ℝ × ℝ → ℝ) (p G : ℝ × (ℝ × ℝ) → ℝ) (t : ℝ)
    (hv : Measurable (fun y => v (t,y)))
    (hb : ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc m V)
    (hp : Integrable (fun z => p (t,z)) (rectangleMeasure Lx Ly))
    (hG : Integrable (fun z => G (t,z)) (rectangleMeasure Lx Ly))
    (hn : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ p (t,z))
    (hq : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), 0 < priceMarginalDensity Ly p t x)
    (hQ : IntegrableOn (fun x => Q (t,x)) (Icc 0 Lx)) :
    Integrable (calibratedPriceDerivative Ly v Q p G t) (rectangleMeasure Lx Ly) := by
  let q := priceMarginalDensity Ly p t
  let A := fun x => ∫ y in Icc 0 Ly, v (t,y)*p (t,(x,y))
  let B := fun x => ∫ y in Icc 0 Ly, v (t,y)*G (t,(x,y))
  let M := fun x => A x / q x
  let F := calibratedDensityFlux Ly v p t
  have bv := hb.mono (fun y hy => (Real.norm_of_nonneg (hm.le.trans hy.1)).le.trans hy.2)
  have bv' : ∀ᵐ z ∂rectangleMeasure Lx Ly, ‖v (t,z.2)‖ ≤ V := Measure.quasiMeasurePreserving_snd.ae bv
  have mv : AEStronglyMeasurable (fun z : ℝ × ℝ => v (t,z.2)) (rectangleMeasure Lx Ly) :=
    (hv.comp measurable_snd).aestronglyMeasurable
  have iA := hp.bdd_mul mv bv'
  have iB := hG.bdd_mul mv bv'
  have low : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), m ≤ M x := by
    filter_upwards [hp.prod_right_ae,iA.prod_right_ae,Measure.ae_ae_of_ae_prod hn,hq] with x hp' ha hn' hq'
    apply (le_div_iff₀ hq').2
    have h := integral_mono_ae (hp'.const_mul m) ha
      (hn'.and hb |>.mono (fun y h => mul_le_mul_of_nonneg_right h.2.1 h.1))
    rwa [integral_const_mul] at h
  have mM : AEStronglyMeasurable (fun x => (M x)⁻¹) (volume.restrict (Icc 0 Lx)) :=
    (iA.aestronglyMeasurable.integral_prod_right'.aemeasurable.div
      hp.aestronglyMeasurable.integral_prod_right'.aemeasurable).inv.aestronglyMeasurable
  have bM : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), ‖(M x)⁻¹‖ ≤ m⁻¹ := low.mono (fun x hx => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans hx))]
    exact inv_anti₀ hm hx)
  have iF : Integrable F (rectangleMeasure Lx Ly) := calibrated_flux_integrable hm _ hv hb _ hp hn
  have nF : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ F z := by
    filter_upwards [hn,Measure.quasiMeasurePreserving_snd.ae hb,Measure.quasiMeasurePreserving_fst.ae low]
      with z hp' hv' hM
    exact div_nonneg (mul_nonneg (hm.le.trans hv'.1) hp') (hm.le.trans hM)
  have mass : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), (∫ y in Icc 0 Ly, F (x,y)) = q x ∧ 0 < q x := by
    filter_upwards [hq,hp.prod_right_ae,Measure.ae_ae_of_ae_prod hn] with x hx hp' hn'
    refine ⟨?_,hx⟩
    rw [← restrict_Ioc_eq_restrict_Icc] at hb hp' hn'
    simpa only [F,calibratedDensityFlux,q,priceMarginalDensity,integral_Icc_eq_integral_Ioc,fibreMeasure] using
      integral_calibrated_flux hm (fun y => p (t,(x,y))) (fun y => v (t,y)) hp' hn' hv hb
  have ik : IntegrableOn (fun x => Q (t,x)-B x*(M x)⁻¹) (Icc 0 Lx) :=
    hQ.sub (iB.integral_prod_left.mul_bdd mM bM)
  have h1 := iB.mul_bdd mM.comp_fst (Measure.quasiMeasurePreserving_fst.ae bM)
  have h2 := conditional_weight_integrable F q _ iF nF mass ik
  apply (h1.add h2).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq,Measure.quasiMeasurePreserving_fst.ae low]
    with z hq' hM
  change v (t,z.2)*G (t,z)*(M z.1)⁻¹ + ((Q (t,z.1)-B z.1*(M z.1)⁻¹)/q z.1)*F z =
    (v (t,z.2)*G (t,z)-B z.1*(v (t,z.2)*(p (t,z)/q z.1)/M z.1))/M z.1 + Q (t,z.1)/q z.1*F z
  change _ + _*(v (t,z.2)*p (t,z)/M z.1) = _ + _*(v (t,z.2)*p (t,z)/M z.1)
  field_simp [show q z.1 ≠ 0 from hq'.ne',(hm.trans_le hM).ne']
  ring

/-- Conversion of all real periodic tests of the original nonlinear forward
equation to the first-order currents, using (15.23) on the same density. -/
theorem forward_density_in_divergence_form {T Lx Ly δ q₀ : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (hδ : δ < 1) (hq₀ : 0 < q₀) (a s b v : ℝ × ℝ → ℝ)
    (p G Y : ℝ × (ℝ × ℝ) → ℝ) (hv : Measurable v)
    (hb : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (hcoeff : ∀ᵐ t ∂activeTimeMeasure T,
      ContDiff ℝ ∞ (fun x => a (t,x)) ∧ ContDiff ℝ ∞ (fun y => s (t,y)) ∧
      Continuous (fun y => b (t,y)) ∧ a (t,Lx) = a (t,0) ∧ s (t,Ly) = s (t,0))
    (hxw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (1,0))
    (hyw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Y (0,1))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w)
    (hm : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx), q₀ ≤ priceMarginalDensity Ly p t x)
    (hw : TestsForwardDensity T Lx Ly a s b v p) :
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → PeriodicXY φ Lx Ly → ∀ β : scalarCompactTests,
      tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
      (∫ t, deriv (β : ℝ → ℝ) t*(∫ z, p (t,z)*φ z ∂rectangleMeasure Lx Ly) -
        β t/2*(∫ z, (a (t,z.1)*calibratedPriceDerivative Ly v (fun w => priceMarginalDensity Ly G w.1 w.2) p G t z +
          (deriv (fun x => a (t,x)) z.1+a (t,z.1))*calibratedDensityFlux Ly v p t z)*partialX φ z +
          (s (t,z.2)*Y (t,z)+(deriv (fun y => s (t,y)) z.2-2*b (t,z.2))*p (t,z))*partialY φ z
          ∂rectangleMeasure Lx Ly) ∂activeTimeMeasure T) = 0 := by
  intro φ hφ hper β hs
  let Q := fun w : ℝ × ℝ => priceMarginalDensity Ly G w.1 w.2
  have hq : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (priceMarginalDensity Ly p t) (fun x => Q (t,x)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres T Lx Ly hx hy p G hxw),
      hxw.1.prod_right_ae,hxw.2.1.prod_right_ae] with t hw hp hG
    exact periodic_interval_weak_marginal _ _ _ _ hp hG hw
  have hD : ∀ᵐ t ∂activeTimeMeasure T, Integrable (calibratedPriceDerivative Ly v Q p G t) (rectangleMeasure Lx Ly) := by
    filter_upwards [hxw.1.prod_right_ae,hxw.2.1.prod_right_ae,Measure.ae_ae_of_ae_prod hn,hq,hm,hb]
      with t hp hG hn hq hm hb
    exact calibrated_price_derivative_integrable (sub_pos.mpr hδ) v Q p G t
      (hv.comp (measurable_const.prodMk measurable_id)) hb hp hG hn
      (hm.mono (fun _ hx => hq₀.trans_le hx)) hq.2.1
  have hfx := periodic_borel_flux_of_spacetime hx hy hδ hq₀ v
    (fun z => priceMarginalDensity Ly p z.1 z.2) Q hv hb p G hxw hn hq
    (hm.mono (fun _ ht => ht.mono (fun _ h => ⟨rfl,h⟩)))
  have hfy := Measure.ae_ae_of_ae_prod (periodic_factor_full_weak_fibres T Lx Ly hx hy p Y hyw)
  apply Eq.trans _ (hw φ hφ hper β hs)
  apply integral_congr_ae
  filter_upwards [hfx,hfy,hcoeff,hD,hxw.1.prod_right_ae,hyw.2.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod hn,hb] with t hfx hfy hc hD hp hY hn hb
  obtain ⟨ca,cs,cb,pa,ps⟩ := hc
  have hi := calibrated_flux_integrable (sub_pos.mpr hδ) (fun y => v (t,y))
    (hv.comp (measurable_const.prodMk measurable_id)) hb (fun z => p (t,z)) hp hn
  have he := forward_generator_divergence (fun z => p (t,z)) (calibratedDensityFlux Ly v p t)
    (calibratedPriceDerivative Ly v Q p G t) (fun z => Y (t,z)) φ
    (fun x => a (t,x)) (fun y => s (t,y)) (fun y => b (t,y)) ca cs cb pa ps hφ hper
    hp hi hD hY hfx.2 hfy
  rw [he]
  ring

theorem marginal_memLp_two {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    (μ : Measure S) (ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : S × Z → ℝ) (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x,y) ∂ν) 2 μ := by
  have hm := hf.aestronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq hm).2
  apply (hf.integrable_sq.integral_prod_left.const_mul (ν.real univ)).mono' (hm.pow 2)
  filter_upwards [hf.integrable_sq.prod_right_ae,hf.aestronglyMeasurable.prodMk_left] with x hi he
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact square_integral_le_mass_mul_square ν _ ((memLp_two_iff_integrable_sq he).2 hi)

/-- Physical L² statement accompanying (15.23). The base variable may be
(time, price). The marginal derivative is obtained by integration of G.
Only (15.20) is used for the normalized fibre, without differentiating v. -/
theorem calibrated_derivative_memLp_two {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    (μ : Measure S) (ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {m V P : ℝ} (hm : 0 < m) (p G v : S × Z → ℝ)
    (hp : MemLp p 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν))
    (hv : AEStronglyMeasurable v (μ.prod ν)) (hb : ∀ᵐ w ∂μ.prod ν, v w ∈ Icc m V)
    (hn : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hq : ∀ᵐ x ∂μ, 0 < ∫ y, p (x,y) ∂ν)
    (hπ : ∀ᵐ x ∂μ, (∫ y, (p (x,y)/(∫ z, p (x,z) ∂ν))^2 ∂ν) ≤ P^2) :
    let q := fun x => ∫ y, p (x,y) ∂ν
    let Q := fun x => ∫ y, G (x,y) ∂ν
    let M := fun x => (∫ y, v (x,y)*p (x,y) ∂ν)/q x
    let B := fun x => ∫ y, v (x,y)*G (x,y) ∂ν
    let F := fun w : S × Z => v w*p w/M w.1
    MemLp F 2 (μ.prod ν) ∧ MemLp (fun w : S × Z =>
      (v w*G w-B w.1*(v w*(p w/q w.1)/M w.1))/M w.1 + Q w.1/q w.1*F w) 2 (μ.prod ν) := by
  intro q Q M B F
  have vt := memLp_top_of_bound hv V (hb.mono (fun w h => (Real.norm_of_nonneg (hm.le.trans h.1)).le.trans h.2))
  have va : MemLp (fun w => v w*p w) 2 (μ.prod ν) := vt.mul hp
  have vb : MemLp (fun w => v w*G w) 2 (μ.prod ν) := vt.mul hG
  have mq := marginal_memLp_two μ ν p hp
  have mQ := marginal_memLp_two μ ν G hG
  have mA := marginal_memLp_two μ ν _ va
  have mB := marginal_memLp_two μ ν _ vb
  have mI : AEStronglyMeasurable (fun x => (M x)⁻¹) μ :=
    (mA.aestronglyMeasurable.aemeasurable.div mq.aestronglyMeasurable.aemeasurable).inv.aestronglyMeasurable
  have low : ∀ᵐ x ∂μ, m ≤ M x := by
    filter_upwards [(hp.integrable (by norm_num)).prod_right_ae,(va.integrable (by norm_num)).prod_right_ae,
      hq,Measure.ae_ae_of_ae_prod hb,Measure.ae_ae_of_ae_prod hn] with x hi ha hq hb hn
    apply (le_div_iff₀ hq).2
    have hh := integral_mono_ae (hi.const_mul m) ha
      ((hb.and hn).mono (fun y h => mul_le_mul_of_nonneg_right h.1.1 h.2))
    rwa [integral_const_mul] at hh
  have bi := low.mono (fun x hx => (Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans hx))).le.trans (inv_anti₀ hm hx))
  have i1 := memLp_top_of_bound mI _ bi
  have i2 := memLp_top_of_bound (μ := μ.prod ν) mI.comp_fst _ (Measure.quasiMeasurePreserving_fst.ae bi)
  have f2 : MemLp F 2 (μ.prod ν) := by
    simp only [F,div_eq_mul_inv]
    exact va.mul i2
  refine ⟨f2,?_⟩
  let k := fun x => (Q x - B x*(M x)⁻¹)*(M x)⁻¹
  have hk : MemLp k 2 μ := (mQ.sub (mB.mul (r := 2) i1)).mul i1
  let π := fun w : S × Z => p w/q w.1
  have mπ : AEStronglyMeasurable π (μ.prod ν) :=
    (hp.aestronglyMeasurable.aemeasurable.div mq.aestronglyMeasurable.comp_fst.aemeasurable).aestronglyMeasurable
  let W := fun w : S × Z => k w.1*π w
  have mw : AEStronglyMeasurable W (μ.prod ν) := hk.aestronglyMeasurable.comp_fst.mul mπ
  have hw : MemLp W 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq mw).2
    apply (integrable_prod_iff (mw.pow 2)).2
    have hsec : ∀ᵐ x ∂μ, Integrable (fun y => (π (x,y))^2) ν := by
      filter_upwards [hp.integrable_sq.prod_right_ae] with x hh
      simpa only [π,div_pow] using hh.div_const ((q x)^2)
    constructor
    · filter_upwards [hsec] with x hh
      simpa only [W,mul_pow,Pi.pow_apply] using hh.const_mul ((k x)^2)
    · apply (hk.integrable_sq.mul_const (P^2)).mono' (mw.pow 2).norm.integral_prod_right'
      filter_upwards [hπ] with x hh
      change ‖∫ y, ‖(k x*π (x,y))^2‖ ∂ν‖ ≤ (k x)^2*P^2
      have normsq (r : ℝ) : ‖r^2‖ = r^2 := Real.norm_of_nonneg (sq_nonneg r)
      simp_rw [normsq,mul_pow,integral_const_mul]
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hh : MemLp (fun w : S × Z => (v w*G w)*(M w.1)⁻¹ + v w*W w) 2 (μ.prod ν) :=
    (vb.mul (r := 2) i2).add (vt.mul hw)
  apply MemLp.ae_eq _ hh
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq,Measure.quasiMeasurePreserving_fst.ae low] with w hq hM
  dsimp only [W,k,π,F]
  field_simp [show q w.1 ≠ 0 from hq.ne',(hm.trans_le hM).ne']
  ring

private theorem spacetime_weak_of_price_sections {T Lx Ly : ℝ} (F D : ℝ × (ℝ × ℝ) → ℝ)
    (hF : Integrable F (activeRectMeasure T Lx Ly)) (hD : Integrable D (activeRectMeasure T Lx Ly))
    (hs : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx (fun x => F (t,(x,y))) (fun x => D (t,(x,y)))) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly F D (1,0) := by
  refine ⟨hF,hD,?_⟩
  intro φ
  let dφ := periodicTimeTestDerivative Lx Ly (1,0) φ
  have iD := periodicTimeTest_product_integrable _ _ _ D hD _ φ.property.1.continuous
  have iF := periodicTimeTest_product_integrable _ _ _ F hF _ (periodicTimeTest_derivative_continuous φ (1,0))
  rw [activeRectMeasure,integral_prod _ iD,integral_prod _ iF,← integral_neg]
  apply integral_congr_ae
  filter_upwards [iD.prod_right_ae,iF.prod_right_ae,hs] with t idt ift ht
  change (∫ z, D (t,z)*φ (t,z) ∂rectangleMeasure Lx Ly) = -(∫ z, F (t,z)*dφ (t,z) ∂rectangleMeasure Lx Ly)
  rw [rectangleMeasure,integral_prod_symm _ idt,integral_prod_symm _ ift,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ht] with y hw
  have de (x : ℝ) : deriv (fun s => φ (t,(s,y))) x = dφ (t,(x,y)) :=
    ((smooth_slice_derivative_x _ (periodicTimeTest_smooth_slice φ t) x y).deriv).trans
      (spatialTimeDerivative_x_slice _ φ.property.1 t (x,y)).symm
  have eq := hw.2.2 (fun x => φ (t,(x,y)))
    ((periodicTimeTest_smooth_slice φ t).comp (contDiff_id.prodMk contDiff_const))
    (by simpa using (φ.property.2 t).1 y 0)
  simpa only [de] using eq

set_option maxHeartbeats 800000 in
/-- Equation (15.23) on the same physical time-price-factor cylinder:
the exact calibrated flux and its distributional price derivative are both
in L². The derivative of the marginal is computed directly from G. -/
theorem calibrated_flux_weak_H1_price {T Lx Ly δ q₀ P : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (hδ : δ < 1) (hq₀ : 0 < q₀) (v : ℝ × ℝ → ℝ) (hv : Measurable v)
    (hb : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly), v (t,y) ∈ Icc (1-δ) (1+δ))
    (p G : ℝ × (ℝ × ℝ) → ℝ) (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (1,0))
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (hG : MemLp G 2 (activeRectMeasure T Lx Ly))
    (hn : ∀ᵐ w ∂activeRectMeasure T Lx Ly, 0 ≤ p w)
    (hsec : ∀ᵐ z ∂activePriceMeasure T Lx, q₀ ≤ priceMarginalDensity Ly p z.1 z.2 ∧
      (∫ y in Icc 0 Ly, (p (z.1,(z.2,y))/priceMarginalDensity Ly p z.1 z.2)^2) ≤ P^2) :
    let Q := fun w : ℝ × ℝ => priceMarginalDensity Ly G w.1 w.2
    let F := fun w : ℝ × (ℝ × ℝ) => calibratedDensityFlux Ly v p w.1 w.2
    let D := fun w : ℝ × (ℝ × ℝ) => calibratedPriceDerivative Ly v Q p G w.1 w.2
    MemLp F 2 (activeRectMeasure T Lx Ly) ∧ MemLp D 2 (activeRectMeasure T Lx Ly) ∧
      HasPeriodicSpaceTimeWeakDerivative T Lx Ly F D (1,0) ∧
      ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
        HasPeriodicIntervalWeakDerivative Lx (fun x => F (t,(x,y))) (fun x => D (t,(x,y))) := by
  intro Q F D
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hb' : ∀ᵐ w ∂activeRectMeasure T Lx Ly, v (w.1,w.2.2) ∈ Icc (1-δ) (1+δ) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · exact hb.mono (fun _ ht => Measure.quasiMeasurePreserving_snd.ae ht)
    · exact measurableSet_Icc.preimage (hv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let V := fun w : (ℝ × ℝ) × ℝ => v (w.1.1,w.2)
  have mV : Measurable V := hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hL := calibrated_derivative_memLp_two (activePriceMeasure T Lx) (volume.restrict (Icc 0 Ly))
    (V := 1+δ) (P := P) (sub_pos.mpr hδ) (p ∘ e) (G ∘ e) V (hp.comp_measurePreserving he) (hG.comp_measurePreserving he)
    mV.aestronglyMeasurable (he.quasiMeasurePreserving.ae hb') (he.quasiMeasurePreserving.ae hn)
    (hsec.mono (fun _ h => hq₀.trans_le h.1)) (hsec.mono (fun _ h => h.2))
  have hF : MemLp F 2 (activeRectMeasure T Lx Ly) := hL.1.comp_measurePreserving (he.symm e)
  have hD : MemLp D 2 (activeRectMeasure T Lx Ly) := hL.2.comp_measurePreserving (he.symm e)
  have hq : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (priceMarginalDensity Ly p t) (fun x => Q (t,x)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres T Lx Ly hx hy p G hw),
      hw.1.prod_right_ae,hw.2.1.prod_right_ae] with t hs hp hG
    exact periodic_interval_weak_marginal _ _ _ _ hp hG hs
  have hh := periodic_borel_flux_of_spacetime hx hy hδ hq₀ v
    (fun z => priceMarginalDensity Ly p z.1 z.2) Q hv hb p G hw hn hq
    ((Measure.ae_ae_of_ae_prod hsec).mono (fun _ h => h.mono (fun _ hh => ⟨rfl,hh.1⟩)))
  have hs := hh.mono (fun _ h => h.2)
  exact ⟨hF,hD,spacetime_weak_of_price_sections F D (hF.integrable (by norm_num))
    (hD.integrable (by norm_num)) hs,hs⟩

/-- Once the scalar circle law is identified, both the raw marginal and the
integrated price derivative are its actual classical jets. The constants for
the flux calculus hold on the entire closed cylinder starting at time zero. -/
theorem marginal_bounds_of_circle_law (d : SmoothPeriodicScalarInput) {Ly : ℝ} (hy : 0 < Ly)
    (p G : ℝ × (ℝ × ℝ) → ℝ) (hw : HasPeriodicSpaceTimeWeakDerivative d.T d.L Ly p G (1,0))
    (hn : ∀ᵐ w ∂activeRectMeasure d.T d.L Ly, 0 ≤ p w)
    (hlaw : ∀ᵐ t ∂activeTimeMeasure d.T,
      Measure.map (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle))
        ((volume.restrict (Icc 0 d.L)).withDensity (fun x => ENNReal.ofReal (priceMarginalDensity Ly p t x))) =
        (d.weakLaw t : Measure UnitAddCircle)) :
    let j := d.classicalDensity.jet
    ∃ c B : ℝ, 0 < c ∧
      (∀ t ∈ Icc 0 d.T, ∀ x, c ≤ j 0 (t,x) ∧ |j 1 (t,x) / j 0 (t,x)| ≤ B) ∧
      ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
        priceMarginalDensity Ly p t x = j 0 (t,x) ∧ priceMarginalDensity Ly G t x = j 1 (t,x) := by
  intro j
  let C := d.classicalDensity
  obtain ⟨c,_,hc,_,hpos⟩ := positive_periodic_cylinder_bounds d.T d.L d.hL (j 0) (C.continuous 0)
    C.positive (C.periodic 0)
  obtain ⟨V,hV,hB⟩ := periodic_cylinder_abs_bound d.T d.L d.hL (j 1) (C.continuous 1) (C.periodic 1)
  refine ⟨c,V/c,hc,?_,?_⟩
  · intro t ht x
    have low := (hpos t ht x).1
    refine ⟨low,?_⟩
    rw [abs_div,abs_of_pos (hc.trans_le low)]
    exact (div_le_div_of_nonneg_right (hB t ht x) (hc.le.trans low)).trans
      (div_le_div_of_nonneg_left hV hc low)
  filter_upwards [hlaw,hw.1.prod_right_ae,hw.2.1.prod_right_ae,Measure.ae_ae_of_ae_prod hn,
    Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres d.T d.L Ly d.hL hy p G hw),
    ae_restrict_mem measurableSet_Ioc] with t hl hp hg hn hs ht
  have ht' : t ∈ Icc 0 d.T := ⟨ht.1.le,ht.2⟩
  have hh := hl.trans (C.law t ht').symm
  have hcirc : Continuous (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle)) :=
    continuous_quotient_mk'.comp (continuous_id.div_const d.L)
  have he := density_ae_eq_of_map_eq (volume.restrict (Icc 0 d.L)) _ (scalarCellRepresentative d.L)
    hcirc.measurable (scalarCellRepresentative_measurable d.L) (scalarCellRepresentative_inverse_ae d.L d.hL)
    (priceMarginalDensity Ly p t) (fun x => j 0 (t,x)) hp.integral_prod_left.aemeasurable
    ((C.continuous 0).comp (continuous_const.prodMk continuous_id)).aemeasurable
    ((Measure.ae_ae_of_ae_prod hn).mono (fun _ h => integral_nonneg_of_ae h))
    (ae_of_all _ (fun x => (C.positive t ht' x).le)) hh
  have hder := periodic_interval_weak_of_smooth d.L d.hL _ _ (C.smooth_space 0 t)
    (C.spatial 0 t) (by simpa using C.periodic 0 t 0)
  exact he.and (periodic_raw_marginal_derivative d.L Ly d.hL _ _ _ _ hp hg hs hder he)

end LSV.CommonMarginal
