/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualFullConditionalEntropyLimit
import LSV.StrongExistence.PeriodicWeakConditionalMoment
import LSV.StrongExistence.PeriodicEntropyMoment
import LSV.StrongExistence.PeriodicReciprocalMomentFields

/-! Identification of the limiting entropy scores with (15.34), using
weak spatial derivatives and the same conditional moment at zero density. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

private theorem half_rootGradient (p D : ℝ) (hp : 0 ≤ p) :
    2*rootGradient (1/2) p D = D/Real.sqrt p := by
  unfold rootGradient
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.rpow_neg hp,← Real.sqrt_eq_rpow]
  ring

private theorem price_score_sqrt_identity (p a w D m : ℝ)
    (hp : 0 ≤ p) (ha : 0 < a) (hw : 0 < w) :
    (p*w)*(D/p-m)/Real.sqrt (p*w/a) =
      Real.sqrt (a*w)*(2*rootGradient (1/2) p D-m*Real.sqrt p) := by
  rw [half_rootGradient p D hp]
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp]
  have hsp := (Real.sqrt_pos.2 hp).ne'
  have hsw := (Real.sqrt_pos.2 hw).ne'
  have hsa := (Real.sqrt_pos.2 ha).ne'
  have hp' : (D - m*p)/Real.sqrt p = D/Real.sqrt p - m*Real.sqrt p := by
    field_simp [hsp]
    rw [Real.sq_sqrt hp.le]
  have hw' : w/Real.sqrt w = Real.sqrt w :=
    (div_eq_iff hsw).mpr (by rw [← pow_two, Real.sq_sqrt hw.le])
  have hnum : p*(D/p-m) = D-m*p := by
    field_simp [hp.ne']
  rw [Real.sqrt_div (mul_nonneg hp.le hw.le),Real.sqrt_mul hp.le,Real.sqrt_mul ha.le]
  calc
    _ = Real.sqrt a*(w/Real.sqrt w)*((p*(D/p-m))/Real.sqrt p) := by
      field_simp [hsp,hsw,hsa,hp.ne']
    _ = _ := by rw [hnum,hw',hp']

private theorem factor_score_sqrt_identity (p η D : ℝ) (hp : 0 ≤ p) (hη : 0 < η) :
    D/Real.sqrt (p*(η^2)⁻¹) = 2*η*rootGradient (1/2) p D := by
  rw [mul_comm (2:ℝ) η,mul_assoc,half_rootGradient p D hp,
    Real.sqrt_mul hp,Real.sqrt_inv,Real.sqrt_sq hη.le]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The two convergent sources are exactly the sources of Definition
15.11, with the original variance and the original signed scalar term. -/
theorem actual_entropy_sources_book (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∀ᵐ z ∂μ,
      let a := g.a (z.1,z.2.1)
      let w := S.actualPriceWeight L z
      let tx := (z.1,z.2.1)
      let c := g.qx tx/g.q tx+partialY g.a tx/a+1
      S.limitEntropyPriceSource L z = Real.sqrt (L.density z)*
        (-g.timeK z-Real.sqrt (a*w)*(g.timeLogX z-S.limitCovarianceMeanField L tx)/2+
          Real.sqrt (a*w)*c*(w⁻¹-1)/2) ∧
      S.limitEntropyFactorSource L z = Real.sqrt (L.density z)*g.timeDriftRem (z.1,z.2.2) := by
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hm := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hm' : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂μ, 0 < g.limitConditionalMoment L.density (z.1,z.2.1) :=
    (he.symm e).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hm)
  filter_upwards [hm',(S.actual_density_active_rect_L1 L).2.1,
    active_rect_ae_cylinder g.T g.initial.Lx g.initial.Ly] with z hM hp ht
  dsimp only
  let a := g.a (z.1,z.2.1)
  let w := S.actualPriceWeight L z
  have hV : 0 < g.timeV z := (g.coeff z.1).pV z.2
  have hw : 0 < w := div_pos hV hM
  have ha : 0 < a := g.positive_a z.1 z.2.1
  have hwInv : (g.timeV z)⁻¹*g.limitConditionalMoment L.density (z.1,z.2.1) = w⁻¹ := by
    unfold w actualPriceWeight
    rw [inv_div,div_eq_mul_inv,mul_comm]
  have hrec : S.limitEntropyReciprocalRoot L z-Real.sqrt (S.limitCenteredPriceDensity L z) =
      Real.sqrt (L.density z)*Real.sqrt w*(w⁻¹-1) := by
    rw [limitEntropyReciprocalRoot,S.limitCenteredPriceDensity_eq_density_weight L z]
    change Real.sqrt ((g.timeV z)⁻¹)*
      (Real.sqrt (g.limitConditionalMoment L.density (z.1,z.2.1))*Real.sqrt (L.density z)) -
      Real.sqrt (L.density z*w) = _
    rw [← mul_assoc,← Real.sqrt_mul (inv_nonneg.mpr hV.le),hwInv,Real.sqrt_inv,Real.sqrt_mul hp]
    field_simp [Real.sqrt_ne_zero'.mpr hw,hw.ne']
    rw [Real.sq_sqrt hw.le]
    ring
  have hroot : S.limitEntropyCalibratedRoot L z = Real.sqrt (L.density z)*Real.sqrt (a*w) := by
    rw [limitEntropyCalibratedRoot,S.limitCenteredPriceDensity_eq_density_weight L z]
    change Real.sqrt a*Real.sqrt (L.density z*w) = _
    rw [Real.sqrt_mul hp,Real.sqrt_mul ha.le]
    ring
  constructor
  · rw [limitEntropyPriceSource,limitEntropyCovarianceSource,hroot,limitEntropyReciprocalSource,
      g.entropyLimitSignedScalarMultiplier_book (z.1,z.2.1) ht.1,hrec]
    change _ = Real.sqrt (L.density z)*
      (-g.timeK z-Real.sqrt (a*w)*(g.timeLogX z-S.limitCovarianceMeanField L (z.1,z.2.1))/2+
        Real.sqrt (a*w)*(g.qx (z.1,z.2.1)/g.q (z.1,z.2.1)+partialY g.a (z.1,z.2.1)/a+1)*(w⁻¹-1)/2)
    rw [Real.sqrt_mul ha.le]
    ring
  · exact mul_comm _ _

/-- The conditional moment stays uniformly positive in the selected
compact cylinder. Its logarithmic derivative identifies the same
price score that appears in (15.34). -/
theorem actual_entropy_log_moment_weak (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (D : ℝ × (ℝ × ℝ) → ℝ)
    (hD : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      HasPeriodicIntervalWeakDerivative g.initial.Lx
        (fun x => Real.log (g.limitConditionalMoment L.density (t,x)))
        (fun x => S.rawPriceDerivativeMean L D (t,x)-g.qx (t,x)/g.q (t,x)+
          S.limitCovarianceMeanField L (t,x)) := by
  obtain ⟨c,hc,hb⟩ := S.sourceMoment_variance_positive_lower hg
  obtain ⟨f,_,hF⟩ := (S.actual_entropy_variance_moment_multipliers hg L).2.2.1.exists_seq_tendsto_ae
  have hC : ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx, c ≤ g.limitConditionalMoment L.density tx := by
    filter_upwards [hF,ae_all_iff.mpr (fun n => hb (L.index (f n)))] with tx ht hl
    exact ge_of_tendsto' ht hl
  filter_upwards [S.actual_conditional_moment_periodic_centered hg L D hD,
    Measure.ae_ae_of_ae_prod hC] with t ht hc'
  have hlog := CommonMarginal.periodic_interval_weak_log g.initial.hLx hc _ _ ht hc'
  refine hlog.congr EventuallyEq.rfl ?_
  filter_upwards [hc'] with x hx
  exact mul_div_cancel_left₀ _ (hc.trans_le hx).ne'

namespace DissipationRepresentative

variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- The factor field agrees with the weak root derivative in (15.34).
The formula is valid also on the zero set. -/
theorem actual_entropy_factor_book :
    r.fullEntropyFactorField =ᵐ[μ]
      fun z => 2*g.timeEta (z.1,z.2.2)*rootGradient (1/2) (L.density z) (r.Dy z) := by
  filter_upwards [(S.actual_density_active_rect_L1 L).2.1] with z hp
  change r.Dy z/Real.sqrt ((g.timeEta (z.1,z.2.2)^2)⁻¹*L.density z) = _
  rw [mul_comm _ (L.density z)]
  exact factor_score_sqrt_identity _ _ _ hp ((g.coeff z.1).peta z.2.2)

/-- The signed price field is (15.34). The score uses the same fixed
conditional moment, with (S + m) as identified by its weak derivative. -/
theorem actual_entropy_price_book (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hD : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hzero : ∀ z,L.density z=0 → D z=0) :
    ∀ᵐ t ∂activeTimeMeasure g.T, ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      r.fullEntropyPriceField (t,z) =
        Real.sqrt (g.a (t,z.1)*S.actualPriceWeight L (t,z))*
          (2*rootGradient (1/2) (L.density (t,z)) (D (t,z))-
            S.rawPriceDerivativeMean L D (t,z.1)*Real.sqrt (L.density (t,z))) := by
  filter_upwards [r.actual_price_centered_score_identity D hD hzero,
    S.actualPriceWeight_positive hg L,Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1]
    with t hD hw hp
  filter_upwards [hD,hw,hp] with z hD hw hp
  change r.centeredDx (t,z)/Real.sqrt (S.limitCenteredPriceDensity L (t,z)/g.a (t,z.1)) = _
  rw [hD,S.limitCenteredPriceDensity_eq_density_weight]
  exact price_score_sqrt_identity _ _ _ _ _ hp (g.positive_a t z.1) hw

/-- The factor Fisher weight is strictly positive on the compact
cylinder. Its energy bound therefore also controls the raw factor
derivative used under the square root. -/
theorem actual_entropy_factor_fisher (hg : g.SmoothFactorTimeProfile) :
    Integrable (fun z => (r.Dy z)^2/L.density z) μ := by
  obtain ⟨c,hc,hcη⟩ := g.factor_diffusion_uniform_lower hg
  apply (r.iy.div_const (c^2)).mono'
    ((r.wy.2.1.aemeasurable.pow_const 2).div
      (S.actual_density_active_rect_L1 L).1.aemeasurable).aestronglyMeasurable
  filter_upwards [active_rect_ae_cylinder g.T g.initial.Lx g.initial.Ly,
    (S.actual_density_active_rect_L1 L).2.1] with z hz hp
  have hη : c ≤ g.timeEta (z.1,z.2.2) := hcη z.1 hz.1 z.2.2
  have hnonneg : 0 ≤ (r.Dy z)^2/L.density z := div_nonneg (sq_nonneg _) hp
  change ‖(r.Dy z)^2/L.density z‖ ≤
    ((g.timeEta (z.1,z.2.2))^2*(r.Dy z)^2/L.density z)/(c^2)
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg,le_div_iff₀ (sq_pos_of_pos hc)]
  rw [mul_comm _ (c^2),mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hη 2) hnonneg

/-- Both scores are identified on the full product measure using the
same weak square-root derivatives, simultaneously with their (L²) bounds. -/
theorem actual_entropy_book_gradients (hg : g.SmoothFactorTimeProfile) :
    ∃ (D Gx Gy : ℝ × (ℝ × ℝ) → ℝ),
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) ∧
      MemLp (fun z => Real.sqrt (L.density z)) 2 μ ∧ MemLp Gx 2 μ ∧ MemLp Gy 2 μ ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (fun z => Real.sqrt (L.density z)) Gx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (fun z => Real.sqrt (L.density z)) Gy (0,1) ∧
      (r.fullEntropyPriceField =ᵐ[μ] fun z =>
        Real.sqrt (g.a (z.1,z.2.1)*S.actualPriceWeight L z)*
          (2*Gx z-S.rawPriceDerivativeMean L D (z.1,z.2.1)*Real.sqrt (L.density z))) ∧
      (r.fullEntropyFactorField =ᵐ[μ] fun z => 2*g.timeEta (z.1,z.2.2)*Gy z) := by
  obtain ⟨D₀,hD₀,hI₀,hz₀,_,_⟩ := S.actual_density_spatial_weak_derivative L 0
  obtain ⟨D,hDm,hD,hzero,he⟩ :=
    hD₀.measurable_zero_representative (Lp.stronglyMeasurable L.density).measurable hz₀
  have hI : Integrable (fun z => (D z)^2/L.density z) μ :=
    hI₀.congr (he.mono (fun z hz => congrArg (fun d : ℝ => d^2/L.density z) hz))
  let Gx := fun z => rootGradient (1/2) (L.density z) (D z)
  let Gy := fun z => rootGradient (1/2) (L.density z) (r.Dy z)
  obtain ⟨hp,hp₀,_⟩ := S.actual_density_active_rect_L1 L
  have hx := memLp_sqrt_gradient _ _ hp.aestronglyMeasurable hp₀ hDm.aestronglyMeasurable hI
  have hy := memLp_sqrt_gradient _ _ hp.aestronglyMeasurable hp₀ r.wy.2.1.aestronglyMeasurable
    (r.actual_entropy_factor_fisher hg)
  have heq : (fun z => Real.sqrt (L.density z)) = fun z => (L.density z)^(1/2:ℝ) :=
    funext (fun z => Real.sqrt_eq_rpow (L.density z))
  refine ⟨D,Gx,Gy,hD,density_sqrt_memLp_two hp hp₀,hx,hy,?_,?_,?_,r.actual_entropy_factor_book⟩
  · rw [heq]
    exact periodic_price_root_chain _ _ _ g.initial.hLx g.initial.hLy _ _ _ hD hp₀ (ae_of_all _ hzero)
      (by norm_num) (by norm_num) (hx.integrable (by norm_num))
  · rw [heq]
    exact periodic_factor_root_chain _ _ _ g.initial.hLx g.initial.hLy _ _ _ r.wy hp₀ (ae_of_all _ r.zy)
      (by norm_num) (by norm_num) (hy.integrable (by norm_num))
  · have hcoord : Measurable (fun z : ℝ × (ℝ × ℝ) => (z.1,z.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have hW : Measurable (S.actualPriceWeight L) :=
      hg.V.continuous.measurable.div ((S.limitConditionalMoment_measurable hg L).comp hcoord)
    have hroot : AEMeasurable (fun z => Real.sqrt (g.a (z.1,z.2.1)*S.actualPriceWeight L z)) μ :=
      (Real.continuous_sqrt.measurable.comp ((g.smooth_a.continuous.measurable.comp hcoord).mul hW)).aemeasurable
    have hs := (S.rawPriceDerivativeMean_measurable L hg D hDm).comp hcoord
    have hP := Real.continuous_sqrt.measurable.comp_aemeasurable hp.aemeasurable
    have hsx : AEMeasurable (fun z => 2*Gx z) μ := hx.aemeasurable.const_mul 2
    have hm : AEMeasurable (fun z =>
        Real.sqrt (g.a (z.1,z.2.1)*S.actualPriceWeight L z)*
          (2*Gx z-S.rawPriceDerivativeMean L D (z.1,z.2.1)*Real.sqrt (L.density z))) μ :=
      hroot.mul (hsx.sub (hs.aemeasurable.mul hP))
    exact ae_eq_prod_of_ae_fibres _ _ (r.full_entropy_signed_fields hg).1.aemeasurable hm
      (r.actual_entropy_price_book hg D hD hzero)

end DissipationRepresentative

end LSV.ClassicalSelectedFiniteDensitySequence
