/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.TriangularHalfHolderComparison
import LSV.StrongExistence.ConditionalMomentSections
import LSV.Centering
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The bounded-variance restart budget (15.8). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV

/-- The two conditional means in (15.8), evaluated under the actual
unweighted conditional law. The bound includes the term from price
dependence of the variance. -/
theorem bounded_variance_conditional_restart_fibre
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (v f ell : E → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv : AEStronglyMeasurable v μ) (hV : ∀ᵐ y ∂μ, v y ∈ Icc vMin vMax)
    (hf : Integrable f μ) (hf₀ : (∫ y, f y ∂μ) = 0) (hℓ : MemLp ell 2 μ) :
    let M := ∫ y, v y ∂μ
    let w := fun y => v y/M
    let m := ∫ y, w y*f y ∂μ
    let n := ∫ y, w y*ell y ∂μ
    let D := fun y => w y*(f y-m)^2
    Integrable D μ →
      M ∈ Icc vMin vMax ∧ (∫ y, (w y)⁻¹ ∂μ)-1 ∈ Icc 0 (vMax/vMin-1) ∧
        m^2 ≤ (vMax/vMin-1)*(∫ y, D y ∂μ) ∧ n^2 ≤ (vMax/vMin)*(∫ y, (ell y)^2 ∂μ) := by
  intro M w m n D hD
  have iv : Integrable v μ := (integrable_const vMax).mono' hv
    (hV.mono (fun _ hz => by rw [Real.norm_of_nonneg (hvMin.le.trans hz.1)]; exact hz.2))
  have hM : M ∈ Icc vMin vMax := by
    exact ⟨by simpa using integral_mono_ae (integrable_const vMin) iv (hV.mono fun _ hz => hz.1),
      by simpa using integral_mono_ae iv (integrable_const vMax) (hV.mono fun _ hz => hz.2)⟩
  have hm : 0 < M := hvMin.trans_le hM.1
  have hw : Integrable w μ := iv.div_const M
  have hw₀ : ∀ᵐ y ∂μ, 0 < w y := hV.mono (fun _ h => div_pos (hvMin.trans_le h.1) hm)
  have hw₁ : ∫ y, w y ∂μ = 1 := by rw [show (∫ y, w y ∂μ) = M/M from integral_div M v,div_self hm.ne']
  have hwm : AEStronglyMeasurable w μ := hw.aestronglyMeasurable
  have hB : ∀ᵐ y ∂μ, ‖w y‖ ≤ vMax/vMin := by
    filter_upwards [hV,hw₀] with y hy hwpos
    rw [Real.norm_of_nonneg hwpos.le]
    exact (div_le_div_of_nonneg_right hy.2 hm.le).trans (div_le_div_of_nonneg_left
      ((hvMin.trans_le hM.1).le.trans hM.2) hvMin hM.1)
  have hI : ∀ᵐ y ∂μ, ‖(w y)⁻¹‖ ≤ vMax/vMin := by
    filter_upwards [hV,hw₀] with y hy hwpos
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le)]
    change (v y/M)⁻¹ ≤ _
    rw [inv_div]
    exact (div_le_div_of_nonneg_right hM.2 (hvMin.le.trans hy.1)).trans
      (div_le_div_of_nonneg_left ((hvMin.trans_le hM.1).le.trans hM.2) hvMin hy.1)
  have hi : Integrable (fun y => (w y)⁻¹) μ :=
    (integrable_const (vMax/vMin)).mono' hwm.aemeasurable.inv.aestronglyMeasurable hI
  have he₁ : (fun y => w y * (w y)⁻¹ * (1 : ℝ)) =ᵐ[μ] (fun _ => 1) := by
    filter_upwards [hw₀] with y hy
    rw [mul_inv_cancel₀ hy.ne',mul_one]
  have he₂ : (fun y => w y * ((w y)⁻¹)^2) =ᵐ[μ] (fun y => (w y)⁻¹) := by
    filter_upwards [hw₀] with y hy
    rw [pow_two,← mul_assoc,mul_inv_cancel₀ hy.ne',one_mul]
  have hcross : Integrable (fun y => w y * (w y)⁻¹ * (1 : ℝ)) μ :=
    (integrable_const 1).congr he₁.symm
  have hsquare : Integrable (fun y => w y * ((w y)⁻¹)^2) μ := hi.congr he₂.symm
  have hiLower : 1 ≤ ∫ y, (w y)⁻¹ ∂μ := by
    have hh := weighted_cauchy_schwarz w (fun y => (w y)⁻¹) (fun _ => 1)
      (hw₀.mono (fun _ hy => hy.le)) hsquare hcross (by simpa only [one_pow,mul_one] using hw)
    rw [integral_congr_ae he₁,integral_congr_ae he₂] at hh
    simpa [hw₁] using hh
  have hiUpper : (∫ y, (w y)⁻¹ ∂μ) ≤ vMax/vMin := by
    have h := integral_mono_ae hi (integrable_const (vMax/vMin))
      (hI.mono (fun _ hz => (le_abs_self _).trans hz))
    simpa using h
  have hD₀ : 0 ≤ ∫ y, D y ∂μ :=
    integral_nonneg_of_ae (hw₀.mono (fun _ hy => mul_nonneg hy.le (sq_nonneg _)))
  have hb := centered_dissipation w f hw₀ hw hi hf (hf.bdd_mul hwm hB) hw₁ hf₀ hD
  refine ⟨hM,⟨sub_nonneg.mpr hiLower,sub_le_sub_right hiUpper _⟩,
    hb.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hiUpper _) hD₀),?_⟩
  have iℓ := hℓ.integrable (by norm_num)
  have iℓ₂ := hℓ.integrable_sq
  have hwℓ₂ : Integrable (fun y => w y*(ell y)^2) μ := iℓ₂.bdd_mul hwm hB
  have hCS := weighted_cauchy_schwarz w ell (fun _ => 1) (hw₀.mono (fun _ hy => hy.le))
    hwℓ₂ (by simpa only [mul_one] using iℓ.bdd_mul hwm hB)
    (by simpa only [one_pow,mul_one] using hw)
  have hn : n^2 ≤ ∫ y, w y*(ell y)^2 ∂μ := by
    simpa only [one_pow,mul_one,hw₁,n] using hCS
  refine hn.trans ?_
  rw [← integral_const_mul]
  exact integral_mono_ae hwℓ₂ (iℓ₂.const_mul (vMax/vMin))
    (hB.mono (fun _ hz => mul_le_mul_of_nonneg_right ((le_abs_self _).trans hz) (sq_nonneg _)))

/-- Removal of the scalar marginal weight on a positive-time strip. The
source term is zero when the variance is independent of price. -/
theorem restart_logMoment_square_integral
    {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (a q m n D P : E → ℝ) (aMin qMin K C : ℝ)
    (haMin : 0 < aMin) (hqMin : 0 < qMin) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable m ν) (hn : AEStronglyMeasurable n ν)
    (hD : Integrable (fun z => a z*q z*D z) ν)
    (hP : Integrable (fun z => q z*P z) ν)
    (h : ∀ᵐ z ∂ν, aMin ≤ a z ∧ qMin ≤ q z ∧ 0 ≤ D z ∧ 0 ≤ P z ∧
      (m z)^2 ≤ K*D z ∧ (n z)^2 ≤ C*P z) :
    MemLp (fun z => m z + n z) 2 ν ∧
      (∫ z, (m z+n z)^2 ∂ν) ≤ 2*(K/(aMin*qMin)*(∫ z, a z*q z*D z ∂ν) +
        C/qMin*(∫ z, q z*P z ∂ν)) ∧
      (n =ᵐ[ν] (fun _ => 0) →
        (∫ z, (m z+n z)^2 ∂ν) ≤ K/(aMin*qMin)*(∫ z, a z*q z*D z ∂ν)) := by
  let cD := K/(aMin*qMin)
  let cP := C/qMin
  have hcD : 0 ≤ cD := by dsimp [cD]; positivity
  have hcP : 0 ≤ cP := by dsimp [cP]; positivity
  have hB : ∀ᵐ z ∂ν, (m z)^2 ≤ cD*(a z*q z*D z) ∧ (n z)^2 ≤ cP*(q z*P z) := by
    filter_upwards [h] with z ⟨ha,hq,hD₀,hP₀,hm,hn⟩
    constructor
    · calc
        _ ≤ K*D z := hm
        _ = cD*(aMin*qMin*D z) := by dsimp [cD]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul ha hq hqMin.le (haMin.le.trans ha)) hD₀) hcD
    · calc
        _ ≤ C*P z := hn
        _ = cP*(qMin*P z) := by dsimp [cP]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hP₀) hcP
  have hm₂ : Integrable (fun z => (m z)^2) ν := (hD.const_mul cD).mono' (hm.pow 2)
    (hB.mono (fun _ h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.1))
  have hn₂ : Integrable (fun z => (n z)^2) ν := (hP.const_mul cP).mono' (hn.pow 2)
    (hB.mono (fun _ h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.2))
  have hmem := ((memLp_two_iff_integrable_sq hm).2 hm₂).add ((memLp_two_iff_integrable_sq hn).2 hn₂)
  have he := integral_mono_ae hm₂ (hD.const_mul cD) (hB.mono fun _ h => h.1)
  have hf := integral_mono_ae hn₂ (hP.const_mul cP) (hB.mono fun _ h => h.2)
  rw [integral_const_mul] at he hf
  refine ⟨hmem,?_,?_⟩
  · have hb := integral_mono (hmem.integrable_sq) ((hm₂.add hn₂).const_mul 2)
      (fun z => show (m z+n z)^2 ≤ 2*((m z)^2+(n z)^2) by nlinarith only [sq_nonneg (m z-n z)])
    rw [integral_const_mul] at hb
    change (∫ z, (m z+n z)^2 ∂ν) ≤ 2*(∫ z, (m z)^2+(n z)^2 ∂ν) at hb
    rw [integral_add hm₂ hn₂] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add he hf) (by norm_num))
  · intro hn₀
    rw [integral_congr_ae (hn₀.mono (fun z hz => by change n z = 0 at hz; rw [hz,add_zero]))]
    exact he

/-- Reconstruct one jointly Borel version from the weak conditional
derivative and the logarithmic energy. Its logarithm has the absolutely
continuous price sections of (15.4). -/
theorem exists_logMomentH1_representative_of_weak_derivative
    {T c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (M g : ℝ × ℝ → ℝ) (hM : Measurable M) (hg : Measurable g)
    (hweak : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasWeakScalarDerivative (fun x => M (t,x)) (fun x => M (t,x)*g (t,x)))
    (hBd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume, M (t,x) ∈ Icc c C)
    (hL2 : ∀ R : ℝ, 0 < R →
      MemLp g 2 ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Icc (-R) R)))) :
    ∃ B : ℝ × ℝ → ℝ, Measurable B ∧ (∀ z, B z ∈ Icc c C) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), (fun x => B (t,x)) =ᵐ[volume] fun x => M (t,x)) ∧
      TriangularLocalLogMomentH1 T B := by
  obtain ⟨F,hF,hsec⟩ := exists_measurable_weak_moment_representative M (fun z => M z*g z) hM (hM.mul hg)
  let B := fun z => max c (min C (F z))
  have hB : ∀ z, B z ∈ Icc c C := fun z => ⟨le_max_left ..,max_le hC (min_le_left ..)⟩
  have he (t : ℝ) (ht : HasWeakScalarDerivative (fun x => M (t,x)) (fun x => M (t,x)*g (t,x)))
      (hb : ∀ᵐ x ∂volume, M (t,x) ∈ Icc c C) :
      (fun x => B (t,x)) =ᵐ[volume] fun x => F (t,x) := by
    filter_upwards [(hsec t ht).1,hb] with x hx hBx
    change M (t,x) = F (t,x) at hx
    dsimp only [B]
    rw [← hx,min_eq_right hBx.2,max_eq_right hBx.1]
  refine ⟨B,measurable_const.max (measurable_const.min hF),hB,?_,?_⟩
  · filter_upwards [hweak,hBd] with t ht hb
    exact (he t ht hb).trans (hsec t ht).1.symm
  · intro R hR
    refine ⟨c,C,g,hc,hL2 R hR,?_⟩
    filter_upwards [hweak,hBd] with t ht hbt
    refine ⟨fun x _ => hB (t,x),?_⟩
    obtain ⟨hEq,hAC,hDer⟩ := hsec t ht
    have hr : -R < R := by linarith
    have hFc : ContinuousOn (fun x => F (t,x)) (Icc (-R) R) := by
      simpa only [uIcc_of_le hr.le] using (hAC (-R) R).continuousOn
    have hBc : ContinuousOn (fun x => B (t,x)) (Icc (-R) R) :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hFc
    have hFB := Measure.eqOn_Icc_of_ae_eq volume hr.ne (ae_restrict_of_ae (he t ht hbt)) hBc hFc
    have hmap : MapsTo (fun x => F (t,x)) (uIcc (-R) R) (Icc c C) := by
      rw [uIcc_of_le hr.le]
      exact fun x hx => (hFB hx) ▸ hB (t,x)
    have hlog : ContDiffOn ℝ 1 Real.log (Icc c C) :=
      contDiffOn_id.log (fun x hx => (hc.trans_le hx.1).ne')
    obtain ⟨K,hK⟩ := hlog.exists_lipschitzOnWith (by simp) (convex_Icc c C) isCompact_Icc
    have hlogAC := hK.comp_absolutelyContinuousOnInterval hmap (hAC (-R) R)
    have hlogD : ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        deriv (fun y => Real.log (F (t,y))) x = g (t,x) := by
      filter_upwards [ae_restrict_of_ae hEq,ae_restrict_of_ae hDer,
        ae_restrict_of_ae (hAC (-R) R).ae_differentiableAt,ae_restrict_mem measurableSet_Icc]
        with x hEq hDer hd hx
      have hx' : x ∈ uIcc (-R) R := by rwa [uIcc_of_le hr.le]
      have hpos : 0 < F (t,x) := hc.trans_le (hmap hx').1
      have hder : HasDerivAt (fun y => F (t,y)) (F (t,x)*g (t,x)) x := by
        have h := (hd hx').hasDerivAt
        rwa [hDer,hEq] at h
      rw [hder.log hpos.ne' |>.deriv]
      field_simp
    intro x hx y hy
    rw [show B (t,x) = F (t,x) from hFB hx,show B (t,y) = F (t,y) from hFB hy]
    have hsub : uIcc x y ⊆ uIcc (-R) R := by
      rw [uIcc_of_le hr.le]
      exact uIcc_subset_Icc hx hy
    calc
      _ = ∫ z in x..y, deriv (fun w => Real.log (F (t,w))) z :=
        (hlogAC.mono hsub).integral_deriv_eq_sub.symm
      _ = _ := intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)) hlogD)

set_option maxHeartbeats 4200000 in
/-- Derive (15.4) on the restarted horizon from the centred and
price-dependence budgets of (15.8), on the same conditional kernel. The
new moment function is a version of that kernel's moment. -/
theorem triangular_logMoment_restart_from_centering
    {T δ vMin vMax aMin : ℝ} (hvMin : 0 < vMin) (hvMax : vMin ≤ vMax) (haMin : 0 < aMin)
    {Y : Type*} [MeasurableSpace Y]
    (u : Kernel (ℝ × ℝ) Y) [IsMarkovKernel u]
    (a q : ℝ × ℝ → ℝ) (v f ell : (ℝ × ℝ) × Y → ℝ)
    (hv : Measurable v) (hf : Measurable f) (hell : Measurable ell) :
    let τ := volume.restrict (Ioc δ T)
    let M := fun tx => ∫ y, v (tx,y) ∂u tx
    let w := fun z : (ℝ × ℝ) × Y => v z/M z.1
    let m := fun tx => ∫ y, w (tx,y)*f (tx,y) ∂u tx
    let n := fun tx => ∫ y, w (tx,y)*ell (tx,y) ∂u tx
    let D := fun tx => ∫ y, w (tx,y)*(f (tx,y)-m tx)^2 ∂u tx
    let P := fun tx => ∫ y, (ell (tx,y))^2 ∂u tx
    (∀ᵐ tx ∂τ.prod volume,
      (∀ᵐ y ∂u tx, v (tx,y) ∈ Icc vMin vMax) ∧
      Integrable (fun y => f (tx,y)) (u tx) ∧ (∫ y, f (tx,y) ∂u tx) = 0 ∧
      MemLp (fun y => ell (tx,y)) 2 (u tx) ∧ Integrable (fun y => w (tx,y)*(f (tx,y)-m tx)^2) (u tx)) →
    (∀ᵐ t ∂τ, HasWeakScalarDerivative (fun x => M (t,x)) (fun x => M (t,x)*(m (t,x)+n (t,x)))) →
    (∀ R : ℝ, 0 < R → ∃ qMin : ℝ, 0 < qMin ∧
      let κ := τ.prod (volume.restrict (Icc (-R) R))
      (∀ᵐ tx ∂κ, aMin ≤ a tx ∧ qMin ≤ q tx) ∧
      Integrable (fun tx => a tx*q tx*D tx) κ ∧ Integrable (fun tx => q tx*P tx) κ) →
    ∃ B : ℝ × ℝ → ℝ, Measurable B ∧ (∀ z, B z ∈ Icc vMin vMax) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 (T-δ)), (fun x => B (t,x)) =ᵐ[volume] fun x => M (δ+t,x)) ∧
      TriangularLocalLogMomentH1 (T-δ) B := by
  intro τ M w m n D P hgood hweak hbudgets
  have hM : Measurable M := (hv.stronglyMeasurable.integral_kernel_prod_right' (κ := u)).measurable
  have hw : Measurable w := hv.div (hM.comp measurable_fst)
  have hm : Measurable m := ((hw.mul hf).stronglyMeasurable.integral_kernel_prod_right' (κ := u)).measurable
  have hn : Measurable n := ((hw.mul hell).stronglyMeasurable.integral_kernel_prod_right' (κ := u)).measurable
  have hB : ∀ᵐ tx ∂τ.prod volume,
      M tx ∈ Icc vMin vMax ∧ (m tx)^2 ≤ (vMax/vMin-1)*D tx ∧ (n tx)^2 ≤ (vMax/vMin)*P tx := by
    filter_upwards [hgood] with tx ⟨hb,hi,hf₀,hℓ,hD⟩
    have H := bounded_variance_conditional_restart_fibre (u tx)
      (fun y => v (tx,y)) (fun y => f (tx,y)) (fun y => ell (tx,y))
      hvMin (hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hb hi hf₀ hℓ hD
    exact ⟨H.1,H.2.2⟩
  let shift (tx : ℝ × ℝ) := (δ+tx.1,tx.2)
  have hshift : MeasurePreserving (fun t : ℝ => δ+t) (volume.restrict (Ioc 0 (T-δ))) τ := by
    have hp := (measurePreserving_add_left volume δ).restrict_preimage (s := Ioc δ T) measurableSet_Ioc
    have he : (fun t : ℝ => δ+t) ⁻¹' Ioc δ T = Ioc 0 (T-δ) := by
      ext t
      simp only [mem_preimage,mem_Ioc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rwa [he] at hp
  have hsm : Measurable shift := (measurable_const.add measurable_fst).prodMk measurable_snd
  have hK : 0 ≤ vMax/vMin-1 := sub_nonneg.mpr ((le_div_iff₀ hvMin).2 (by simpa using hvMax))
  have hC : 0 ≤ vMax/vMin := div_nonneg (hvMin.le.trans hvMax) hvMin.le
  apply exists_logMomentH1_representative_of_weak_derivative hvMin hvMax (M ∘ shift)
    ((m+n) ∘ shift) (hM.comp hsm) ((hm.add hn).comp hsm)
  · exact hshift.quasiMeasurePreserving.ae hweak
  · exact hshift.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod (hB.mono fun _ h => h.1))
  · intro R hR
    obtain ⟨qMin,hqMin,hq,hD,hP⟩ := hbudgets R hR
    let κ := τ.prod (volume.restrict (Icc (-R) R))
    have hκ : κ ≤ τ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
    have hh : ∀ᵐ z ∂κ, aMin ≤ a z ∧ qMin ≤ q z ∧ 0 ≤ D z ∧ 0 ≤ P z ∧
        (m z)^2 ≤ (vMax/vMin-1)*D z ∧ (n z)^2 ≤ (vMax/vMin)*P z := by
      filter_upwards [hq,ae_mono hκ hB,ae_mono hκ hgood] with z hq hb hg
      exact ⟨hq.1,hq.2,integral_nonneg_of_ae (hg.1.mono fun _ hy =>
        mul_nonneg (div_nonneg (hvMin.le.trans hy.1) (hvMin.le.trans hb.1.1)) (sq_nonneg _)),
        integral_nonneg (fun _ => sq_nonneg _),hb.2.1,hb.2.2⟩
    have hLp := (restart_logMoment_square_integral κ a q m n D P aMin qMin _ _ haMin hqMin hK hC
      hm.aestronglyMeasurable hn.aestronglyMeasurable hD hP hh).1
    exact hLp.comp_measurePreserving (hshift.prod (MeasurePreserving.id (volume.restrict (Icc (-R) R))))

end LSV
