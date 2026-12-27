/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyEntropyTimeTest
import LSV.StrongExistence.EnergyLemma1514
import LSV.StrongExistence.CalibratedEntropyFields
import LSV.StrongExistence.Proposition1513General
import LSV.StrongExistence.WeakRelativeFibreIdentities

/-! Exact centred conditional entropy for the periodic energy class. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- Equality in the centred entropy test of Definition 15.11. The
calibration and its logarithmic derivative are those of this density. -/
def PeriodicFisherDensity.HasConditionalEntropyIdentityAt {T Lx Ly : ℝ}
    (p : PeriodicFisherDensity T Lx Ly) (d : ℝ → PeriodicLSVCoefficients)
    (q qx : ℝ × ℝ → ℝ) (q₀ : ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) : Prop :=
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
  let M := p.varianceMoment V q
  let mLog := p.varianceMomentLogDerivative V Vx q qx
  let S := fun tx => qx tx/q tx
  let n := p.tiltedVarianceLogDerivative V Vx
  let A := p.entropyPriceField d M S mLog n
  let B := p.entropyFactorField d
  let F := p.entropyPriceSource d M S n
  let Z := p.entropyFactorSource d
  let E := fun t => ∫ z, p.density (t,z)*Real.log (p.density (t,z)/q (t,z.1)) ∂rectangleMeasure Lx Ly
  let E₀ := ∫ z, p₀ z*Real.log (p₀ z/q₀ z.1) ∂rectangleMeasure Lx Ly
  Integrable (fun z => p₀ z*Real.log (p₀ z/q₀ z.1)) (rectangleMeasure Lx Ly) ∧
  MemLp E ∞ (activeTimeMeasure T) ∧
  ∀ β : scalarCompactTests, β T=0 →
    -(∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-E₀*β 0+
      (∫ w, β w.1*((A w)^2+2*(d w.1).rho w.2*A w*B w+(B w)^2) ∂activeRectMeasure T Lx Ly)/2 =
        ∫ w, β w.1*(A w*F w+B w*Z w) ∂activeRectMeasure T Lx Ly

/-- The centred identity implies the admissibility inequality, with
the same initial entropy. -/
theorem PeriodicFisherDensity.HasConditionalEntropyIdentityAt.admissible
    {T Lx Ly : ℝ} {p : PeriodicFisherDensity T Lx Ly} {d : ℝ → PeriodicLSVCoefficients}
    {q qx : ℝ × ℝ → ℝ} {q₀ : ℝ → ℝ} {p₀ : ℝ × ℝ → ℝ}
    (h : p.HasConditionalEntropyIdentityAt d q qx q₀ p₀) :
    p.HasConditionalEntropyBoundAt d q qx q₀ p₀ := by
  refine ⟨h.1,h.2.1,fun β hb _ => (h.2.2 β ?_).le⟩
  exact Function.notMem_support.mp fun ht => (lt_irrefl T) (hb (subset_tsupport _ ht))

private theorem scalar_weak_jets {T Lx : ℝ} (hx : 0 < Lx)
    (d : ℝ → PeriodicLSVCoefficients) (q qx : ℝ × ℝ → ℝ)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx)
    (cqx : Continuous qx) (perQ : ∀ t, Function.Periodic (fun x => q (t,x)) Lx)
    (dq : ∀ t x, HasDerivAt (fun y => q (t,y)) (qx (t,x)) x) :
    (∀ᵐ t ∂activeTimeMeasure T, t∈Icc 0 T) ∧
    (∀ᵐ t ∂activeTimeMeasure T,
      HasPeriodicIntervalWeakDerivative Lx (fun x => q (t,x)) (fun x => qx (t,x))) ∧
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => (d t).a x*q (t,x)) (fun x => deriv (d t).a x*q (t,x)+(d t).a x*qx (t,x))) := by
  have ht : ∀ᵐ t ∂activeTimeMeasure T, t∈Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
  have cq₁ (t : ℝ) : ContDiff ℝ 1 (fun x => q (t,x)) := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (dq t x).differentiableAt,?_⟩
    rw [show deriv (fun x => q (t,x)) = (fun x => qx (t,x)) from funext fun x => (dq t x).deriv]
    exact cqx.comp (continuous_const.prodMk continuous_id)
  refine ⟨ht,ht.mono ?_,ht.mono ?_⟩
  · intro t _
    exact periodic_interval_weak_of_ac Lx hx _ _ _ EventuallyEq.rfl
      (cq₁ t).contDiffOn.absolutelyContinuousOnInterval
      (by simpa only [zero_add] using perQ t 0) (ae_of_all _ (dq t))
  · intro t ht
    have ca : ContDiff ℝ 1 (d t).a := (d t).sa.of_le (by simp)
    have ap : Function.Periodic (d t).a Lx := perX t ht ▸ (d t).per_a
    exact periodic_interval_weak_of_ac Lx hx _ _ _ EventuallyEq.rfl
      (ca.mul (cq₁ t)).contDiffOn.absolutelyContinuousOnInterval
      (by simpa only [zero_add,Pi.mul_apply] using (ap.mul (perQ t)) 0)
      (ae_of_all _ fun x => ((ca.differentiable (by simp) x).hasDerivAt.mul (dq t x)))

set_option maxHeartbeats 850000 in
/-- Rewrite the integrated joint-minus-scalar identity as exact centred
admissibility. This uses the Fisher representative and the two spatial
currents of the very same energy density. -/
theorem CalibratedDensityFields.energy_admissibility_of_conditional_balance {T Lx Ly : ℝ}
    (p : CalibratedDensityFields) (d : ℝ → PeriodicLSVCoefficients)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) {v₀ v₁ : ℝ} (hv₀ : 0 < v₀)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly)) (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (p₀ : ℝ × ℝ → ℝ) (i₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (n₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (q qx : ℝ × ℝ → ℝ) (q₀ : ℝ → ℝ) (cq : Continuous q) (cqx : Continuous qx)
    (qp : ∀ t, Function.Periodic (fun x => q (t,x)) Lx) (pq : ∀ t∈Icc 0 T, ∀ x, 0 < q (t,x))
    (qinit : ∀ x, q (0,x)=q₀ x) (dq : ∀ t x, HasDerivAt (fun y => q (t,y)) (qx (t,x)) x)
    (hq : p.scalarMarginal Ly =ᵐ[activePriceMeasure T Lx] q)
    (m : ℝ × ℝ → ℝ) (hm : MemLp m 2 (activePriceMeasure T Lx))
    (hDm : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => Real.log (p.conditionalVariance Ly d (t,x))) (fun x => m (t,x)))
    (iJ : MemLp (fun w => p.priceFluxDerivative d (p.conditionalVariance Ly d) m w+
        p.priceFlux d (p.conditionalVariance Ly d) w+2*p.mixedFluxDerivative d (p.conditionalVariance Ly d) w)
      2 (activeRectMeasure T Lx Ly))
    (hF : Integrable (fun w => (p.priceDerivative w^2+p.factorDerivative w^2)/p.density w)
      (activeRectMeasure T Lx Ly))
    (U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)))
    (hU : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p.density (t,z))
    (hE : let M := p.conditionalVariance Ly d
      let F := fun w => energyDiffusionQuadratic d M p.priceDerivative p.factorDerivative w/p.density w+
        energyPriceDrift d M m w*p.priceDerivative w+energyFactorDrift d w*p.factorDerivative w
      ∀ t ∈ Icc 0 T,
        ((∫ z, U t z*Real.log (U t z/q (t,z.1)) ∂rectangleMeasure Lx Ly)-
          (∫ z, p₀ z*Real.log (p₀ z/q (0,z.1)) ∂rectangleMeasure Lx Ly)) =
          -(∫ w, F w ∂activeRectMeasure t Lx Ly)-
            ∫ r in 0..t, ∫ x in Icc 0 Lx,
              ((deriv (deriv (d r).a) x + deriv (d r).a x)*q (r,x)-(d r).a x*qx (r,x)^2/q (r,x))/2) :
    ∃ P : PeriodicFisherDensity T Lx Ly, P.density=p.density ∧ P.HasConditionalEntropyIdentityAt d q qx q₀ p₀ := by
  let μ := activeRectMeasure T Lx Ly
  let M₀ := p.conditionalVariance Ly d
  let F₀ := fun w => energyDiffusionQuadratic d M₀ p.priceDerivative p.factorDerivative w/p.density w+
    energyPriceDrift d M₀ m w*p.priceDerivative w+energyFactorDrift d w*p.factorDerivative w
  have hAS (g : ℝ × (ℝ × ℝ) → ℝ) (ig : Integrable g μ) :
      AEStronglyMeasurable (fun w => g w^2/p.density w) μ :=
    ((ig.aemeasurable.pow_const 2).div hp.aemeasurable).aestronglyMeasurable
  have iF (g : ℝ × (ℝ × ℝ) → ℝ) (ig : Integrable g μ)
      (h : ∀ w, g w^2 ≤ p.priceDerivative w^2+p.factorDerivative w^2) :
      Integrable (fun w => g w^2/p.density w) μ := by
    apply hF.mono' (hAS g ig)
    filter_upwards [np] with w hw
    change 0 ≤ p.density w at hw
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hw)]
    exact div_le_div_of_nonneg_right (h w) hw
  have ix := iF p.priceDerivative hwx.2.1 (fun w => le_add_of_nonneg_right (sq_nonneg _))
  have iy := iF p.factorDerivative hwy.2.1 (fun w => le_add_of_nonneg_left (sq_nonneg _))
  let P := p.toFisherDensity hx hy hp np hwx hwy ix iy
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
  let M := P.varianceMoment V q
  let mLog := P.varianceMomentLogDerivative V Vx q qx
  let n := P.tiltedVarianceLogDerivative V Vx
  let S := fun tx => qx tx/q tx
  let c := PeriodicFisherDensity.entropyScalar d S
  let J := P.priceCurrent d M mLog
  let K := P.factorCurrent d
  let W := fun w => -(P.priceDerivative w*J w+P.factorDerivative w*K w)/P.density w
  let L := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  have qpos (w : ℝ × ℝ) (hw : w∈L) : 0 < q w := pq w.1 hw.1 w.2
  have ca := hd.price.continuousOn.mono (show L ⊆ Icc 0 T ×ˢ univ from fun _ hw => ⟨hw.1,mem_univ _⟩)
  have cax : ContinuousOn (fun tx : ℝ × ℝ => deriv (d tx.1).a tx.2) L := by
    apply ((continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1).mono
      (show L ⊆ Icc 0 T ×ˢ univ from fun _ hw => ⟨hw.1,mem_univ _⟩)).congr
    exact fun _ _ => fderiv_apply_one_eq_deriv.symm
  have cS : ContinuousOn S L := cqx.continuousOn.div cq.continuousOn (fun w hw => (qpos w hw).ne')
  have cc : ContinuousOn c L :=
    (cS.add (cax.div ca (fun w _ => ((d w.1).pa w.2).ne'))).add continuousOn_const
  have bs := memLp_top_of_continuousOn_price_cell cS
  have bac := memLp_top_of_continuousOn_price_cell ((ca.mul cc).div_const 2)
  have cAQ := (memLp_top_of_continuousOn_price_cell
    ((cax.mul cq.continuousOn).add (ca.mul cqx.continuousOn))).aemeasurable
  have cρ : MemLp (fun w : ℝ × (ℝ × ℝ) => (d w.1).rho w.2) ∞ μ :=
    memLp_top_of_continuousOn_cylinder (hd.correlation.continuousOn.mono (fun w hw => ⟨hw.1,mem_univ _⟩))
  obtain ⟨ht,hQx,hAQ⟩ := scalar_weak_jets hx d q qx perX cqx qp dq
  have pq' : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx :=
    (Measure.quasiMeasurePreserving_fst.ae ht).mono (fun w hw => pq w.1 hw w.2)
  obtain ⟨hP,hC,_,_,_,hM,bσ,iA,iB,iF',iZ,imL,inL,idL,biσ⟩ :=
    P.calibrated_entropy_fields d q qx hT hx hy perX perY hd hv₀ hv hq cq.continuousOn
      cqx.continuousOn qpos cqx.aemeasurable hQx
  have eM : M₀ =ᵐ[activePriceMeasure T Lx] M :=
    hq.mono (fun w hw => congrArg (fun z => P.varianceNumerator V w/z) hw)
  have em : m =ᵐ[activePriceMeasure T Lx] mLog := by
    apply ae_eq_prod_of_ae_fibres (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) hm.aemeasurable imL.aemeasurable
    filter_upwards [hDm,idL,Measure.ae_ae_of_ae_prod eM] with t hd hL hM'
    have hlog := hM'.mono (fun x hx' => congrArg Real.log hx')
    exact (hd.congr hlog EventuallyEq.rfl).derivative_unique hL hx
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let J₀ := fun w => p.priceFluxDerivative d M₀ m w+p.priceFlux d M₀ w+2*p.mixedFluxDerivative d M₀ w
  let K₀ := fun w => p.factorFluxDerivative d w-2*p.driftFlux d w
  have ed := p.toFisherDensity_derivatives hx hy hp np hwx hwy ix iy
  have eJ : ∀ᵐ w ∂μ, J w=J₀ w/2 ∧ K w=K₀ w/2 := by
    filter_upwards [ed,e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (eM.and em))]
      with w hw h
    obtain ⟨eX,eY,_⟩ := hw
    have eM' : M₀ (w.1,w.2.1)=M (w.1,w.2.1) := h.1
    have em' : m (w.1,w.2.1)=mLog (w.1,w.2.1) := h.2
    have dp : P.density w=p.density w := rfl
    unfold J K J₀ K₀ PeriodicFisherDensity.priceCurrent PeriodicFisherDensity.factorCurrent
      PeriodicFisherDensity.priceFluxDerivative PeriodicFisherDensity.priceFlux
      PeriodicFisherDensity.mixedFluxDerivative PeriodicFisherDensity.factorFluxDerivative
      PeriodicFisherDensity.driftFlux priceFluxDerivative priceFlux mixedFluxDerivative factorFluxDerivative driftFlux
    dsimp only
    rw [dp,show P.priceDerivative w=p.priceDerivative w from eX,
      show P.factorDerivative w=p.factorDerivative w from eY,← eM',← em']
    constructor <;> ring
  have iJ' : MemLp J 2 μ := by
    refine ((show MemLp J₀ 2 μ from iJ).const_mul (1/2)).ae_eq ?_
    filter_upwards [eJ] with w hw
    change (1/2:ℝ)*J₀ w=J w
    rw [hw.1]
    ring
  have en : MemLp (mLog-n) 2 (activePriceMeasure T Lx) := imL.sub (inL.mono_exponent le_top)
  obtain ⟨iQ,iU,iW,hslice⟩ := P.centered_entropy_work_slices d q qx mLog n hx hy
    hM pq' hq cqx.aemeasurable cAQ hQx hAQ hP hC cρ bs bac biσ en iJ' iA iB iF' iZ
  let A := P.entropyPriceField d M S mLog n
  let B := P.entropyFactorField d
  let F := P.entropyPriceSource d M S n
  let Z := P.entropyFactorSource d
  let Q := fun w => (A w)^2+2*(d w.1).rho w.2*A w*B w+(B w)^2
  let G := fun w => A w*F w+B w*Z w
  let R := fun t => ∫ z, -(Q (t,z))/2+G (t,z) ∂rectangleMeasure Lx Ly
  let E := fun t => ∫ z, p.density (t,z)*Real.log (p.density (t,z)/q (t,z.1)) ∂rectangleMeasure Lx Ly
  let E₀ := ∫ z, p₀ z*Real.log (p₀ z/q₀ z.1) ∂rectangleMeasure Lx Ly
  have ir : Integrable (fun w => -Q w/2+G w) μ := (iQ.neg.div_const 2).add iU
  have iR : Integrable R (activeTimeMeasure T) := ir.integral_prod_left
  have eqF : W =ᵐ[μ] fun w => -F₀ w := by
    filter_upwards [eJ,ed] with w hj he
    have hpw : P.density w=p.density w := rfl
    change -(P.priceDerivative w*J w+P.factorDerivative w*K w)/P.density w=_
    rw [he.1,he.2.1,hj.1,hj.2,hpw]
    obtain ⟨hx',hy'⟩ := p.energy_current_eq d M₀ m w
    change J₀ w = _ at hx'
    change K₀ w = _ at hy'
    rw [hx',hy']
    by_cases hz : p.density w=0
    · have hr : P.root w=0 := by
        change Real.sqrt (P.density w)=0
        rw [hpw,hz,Real.sqrt_zero]
      have hX : p.priceDerivative w=0 := he.1.symm.trans (by
        change 2*P.root w*P.rootPriceDerivative w=0
        rw [hr,mul_zero,zero_mul])
      have hY : p.factorDerivative w=0 := he.2.1.symm.trans (by
        change 2*P.root w*P.rootFactorDerivative w=0
        rw [hr,mul_zero,zero_mul])
      simp [F₀,hz,hX,hY]
    · unfold F₀ energyDiffusionQuadratic
      field_simp [hz]
      ring
  have iF₀ : Integrable F₀ μ :=
    iW.neg.congr (eqF.mono (fun w hw => by
      change -W w=F₀ w
      rw [show W w= -F₀ w from hw,neg_neg]))
  let Srate := fun t => ∫ x in Icc 0 Lx,
    ((deriv (deriv (d t).a) x + deriv (d t).a x)*q (t,x)-(d t).a x*qx (t,x)^2/q (t,x))/2
  have hsRate (t : ℝ) (ht' : t ∈ Icc 0 T) : Srate t =
      -(∫ x in Icc 0 Lx, S (t,x)*((d t).a x*c (t,x)*q (t,x)/2)) := by
    exact scalar_entropy_rate_eq_neg_score_work hx.le (d t).a _ _
      ((d t).sa.of_le (by simp)) (cq.comp (continuous_const.prodMk continuous_id))
      (cqx.comp (continuous_const.prodMk continuous_id)) (d t).pa (pq t ht')
      (perX t ht' ▸ (d t).per_a) (qp t) (dq t)
  have rate : ∀ᵐ t ∂activeTimeMeasure T,
      R t=-(∫ z, F₀ (t,z) ∂rectangleMeasure Lx Ly)-Srate t := by
    filter_upwards [ht,hslice,Measure.ae_ae_of_ae_prod eqF] with t ht hs he
    change R t = _ at hs
    rw [hs,hsRate t ht,sub_neg_eq_add]
    congr 1
    exact (integral_congr_ae he).trans (integral_neg (fun z => F₀ (t,z)))
  have iS : Integrable Srate (activeTimeMeasure T) := by
    have is := (memLp_top_of_continuousOn_price_cell
      ((cS.mul (((ca.mul cc).mul cq.continuousOn).div_const 2)))).integrable (by norm_num)
    refine is.integral_prod_left.neg.congr ?_
    exact ht.mono (fun t hw => (hsRate t hw).symm)
  have ePrimitive : E =ᵐ[activeTimeMeasure T] fun t => E₀+(∫ r in 0..t, R r) := by
    filter_upwards [ht,hU] with t ht he
    have he' : (∫ z, U t z*Real.log (U t z/q (t,z.1)) ∂rectangleMeasure Lx Ly)=E t :=
      integral_congr_ae (he.mono (fun z hz => congrArg (fun u => u*Real.log (u/q (t,z.1))) hz))
    have h0 : (∫ z, p₀ z*Real.log (p₀ z/q (0,z.1)) ∂rectangleMeasure Lx Ly)=E₀ := by
      simp only [qinit,E₀]
    have hRate : ∀ᵐ r ∂activeTimeMeasure t, R r=-(∫ z, F₀ (r,z) ∂rectangleMeasure Lx Ly)-Srate r :=
      ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) rate
    have hF_t : Integrable F₀ (activeRectMeasure t Lx Ly) :=
      iF₀.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) le_rfl)
    have iS_t := iS.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2))
    have ee : (∫ r in 0..t, R r)=-(∫ w, F₀ w ∂activeRectMeasure t Lx Ly)-(∫ r in 0..t, Srate r) := by
      rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
      change (∫ r, R r ∂activeTimeMeasure t)=-(∫ w, F₀ w ∂activeRectMeasure t Lx Ly)-
        (∫ r, Srate r ∂activeTimeMeasure t)
      rw [integral_congr_ae hRate]
      have eSub : (∫ r, -(∫ z, F₀ (r,z) ∂rectangleMeasure Lx Ly)-Srate r ∂activeTimeMeasure t) =
          (∫ r, -(∫ z, F₀ (r,z) ∂rectangleMeasure Lx Ly) ∂activeTimeMeasure t)-
            (∫ r, Srate r ∂activeTimeMeasure t) := by
        simpa only [Pi.neg_apply] using integral_sub hF_t.integral_prod_left.neg iS_t
      rw [eSub,integral_neg, ← integral_prod _ hF_t]
      rfl
    have hl := hE t ht
    change _ = -(∫ w, F₀ w ∂activeRectMeasure t Lx Ly)-_ at hl
    rw [he',h0,← ee] at hl
    linarith only [hl]
  obtain ⟨Ebounded,ET⟩ := conditional_entropy_time_test_of_primitive hT E R E₀ iR ePrimitive
  have pq₀ (x : ℝ) : 0 < q₀ x := (qinit x) ▸ pq 0 (left_mem_Icc.2 hT.le) x
  have cq₀ : Continuous q₀ :=
    (cq.comp (continuous_const.prodMk continuous_id)).congr (fun x => qinit x)
  let a₀ := fun z : ℝ × ℝ => Real.log (q₀ z.1)
  have cqlog : Continuous a₀ := (cq₀.log (fun x => (pq₀ x).ne')).comp continuous_fst
  obtain ⟨B₀,b₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) cqlog.continuousOn
  have bqlog : MemLp a₀ ∞ (rectangleMeasure Lx Ly) :=
    memLp_top_of_bound cqlog.aestronglyMeasurable B₀ ((rectangleMeasure_ae_mem Lx Ly).mono b₀)
  have iE₀ := integrable_density_log_div_of_memLp_two p₀ (fun z => q₀ z.1) i₀ n₀
    (ae_of_all _ (fun z => pq₀ z.1)) bqlog
  refine ⟨P,rfl,iE₀,Ebounded,?_⟩
  intro β hβ
  have hβc : Continuous (fun w : ℝ × (ℝ × ℝ) => β w.1) :=
    β.property.1.continuous.comp continuous_fst
  have hwQ := integrable_cylinder_continuousOn_mul hβc.continuousOn (show Integrable Q μ from iQ)
  have hwG := integrable_cylinder_continuousOn_mul hβc.continuousOn (show Integrable G μ from iU)
  have hwR := integrable_cylinder_continuousOn_mul hβc.continuousOn ir
  have fubini : (∫ t, β t*R t ∂activeTimeMeasure T) = ∫ w, β w.1*(-Q w/2+G w) ∂μ := by
    change _ = ∫ w, β w.1*(-Q w/2+G w) ∂(activeTimeMeasure T).prod (rectangleMeasure Lx Ly)
    rw [integral_prod _ hwR]
    simp only [R,integral_const_mul]
  have split : (∫ w, β w.1*(-Q w/2+G w) ∂μ)=
      -(∫ w, β w.1*Q w ∂μ)/2+(∫ w, β w.1*G w ∂μ) := by
    have hsplit : (∫ w, β w.1*(-Q w/2+G w) ∂μ)=
        ∫ w, -(β w.1*Q w)/2+β w.1*G w ∂μ :=
      integral_congr_ae (ae_of_all _ (fun w => by ring))
    rw [hsplit]
    have eAdd : (∫ w, -(β w.1*Q w)/2+β w.1*G w ∂μ)=
        (∫ w, -(β w.1*Q w)/2 ∂μ)+(∫ w, β w.1*G w ∂μ) := by
      simpa only [Pi.neg_apply] using integral_add (hwQ.neg.div_const 2) hwG
    rw [eAdd,integral_div,integral_neg]
  have htest := ET β hβ
  rw [fubini,split] at htest
  change -(∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-E₀*β 0+
    (∫ w, β w.1*Q w ∂μ)/2=∫ w, β w.1*G w ∂μ
  linarith only [htest]

set_option maxHeartbeats 650000 in
/-- The energy hypotheses of Lemma 15.14 imply equality in (15.35)
with the original density, the actual marginal and the initial entropy. -/
theorem _root_.DufetelleMath.MathematicalFinance.energy_class_entropy_admissibility
    {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T)
    {a₀ a₁ v₀ v₁ η₀ ρstar P : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (hv₁ : 0 < v₁) (hη₀ : 0 < η₀) (hρstar : ρstar < 1)
    (haB : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hV : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hC : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly,
      η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar)
    (hπ : (∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, (p.density (tx.1,(tx.2,y))/p.scalarMarginal Ly tx)^2)≤P^2) ∨
      p.HasEnergyMomentProduct d T Lx Ly)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hX : MemLp p.priceDerivative 2 (activeRectMeasure T Lx Ly))
    (hY : MemLp p.factorDerivative 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (n₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (q₀ : ℝ → ℝ) (cq₀ : ContDiff ℝ ∞ q₀) (pq₀ : ∀ x, 0 < q₀ x)
    (per₀ : Function.Periodic q₀ Lx) (hq₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] q₀)
    (hw : let M := p.conditionalVariance Ly d
      TestsPeriodicForward T Lx Ly p.density p₀
        (periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d)))
    (law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl : ContinuousOn law (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p.density (t,z)))).map (normalizedTorusPoint Lx Ly))
    (h₀ : (law 0 : Measure _) =
      ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly)) :
    ∃ (P : PeriodicFisherDensity T Lx Ly) (q qx : ℝ × ℝ → ℝ),
      P.density=p.density ∧ p.scalarMarginal Ly =ᵐ[activePriceMeasure T Lx] q ∧
      (∀ x, q (0,x)=q₀ x) ∧ (∀ t x, HasDerivAt (fun y => q (t,y)) (qx (t,x)) x) ∧
      P.HasConditionalEntropyIdentityAt d q qx q₀ p₀ ∧ P.HasOwnConditionalEntropyBound d p₀ := by
  obtain ⟨q,qx,cq,cqx,qp,pq,qinit,dq,hq,m,hm,hDm,iJ,_,_,_,U,_,_,hU,hF,_,_,_,_,hE⟩ :=
    p.lemma1514_from_book d hT hx hy perX perY hd ha₀ hv₀ hv₁ hη₀ hρstar haB hV hC hπ
      hp hX hY hwx hwy np p₀ i₀ n₀ q₀ cq₀ pq₀ per₀ hq₀ hw law hl hμ h₀
  obtain ⟨P,eP,h⟩ := p.energy_admissibility_of_conditional_balance d hT hx hy perX perY hd hv₀ hV
    hp np hwx hwy p₀ i₀ n₀ q qx q₀ cq cqx qp pq qinit dq hq m hm hDm iJ hF U hU (fun t ht => (hE t ht).2)
  obtain ⟨_,hQx,_⟩ := scalar_weak_jets hx d q qx perX cqx qp dq
  have hQ : (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, P.density (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure T Lx] q := by
    rw [eP]
    exact hq
  have hD := periodic_price_derivative_marginal hx hy P.density P.priceDerivative q qx
    (P.density_gradients hx hy).1 hQ cqx.aemeasurable hQx
  have had : P.HasOwnConditionalEntropyBound d p₀ :=
    h.admissible.congr_marginal hQ.symm hD.symm hq₀.symm
  exact ⟨P,q,qx,eP,hq,qinit,dq,h,had⟩

set_option maxHeartbeats 650000 in
/-- The entropy identity places energy solutions of Lemma 15.14 in the
weak–strong uniqueness class of Proposition 15.13. -/
theorem CalibratedDensityFields.lemma1514_weak_strong_uniqueness
    {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (d : ℝ → PeriodicLSVCoefficients) (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T)
    {a₀ a₁ v₀ v₁ η₀ ρstar P : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (hv₁ : 0 < v₁) (hη₀ : 0 < η₀) (hρstar : ρstar < 1)
    (haB : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hV : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hC : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly,
      η₀ ≤ (d w.1).eta w.2.2 ∧ |(d w.1).rho w.2|≤ρstar)
    (hπ : (∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, (p.density (tx.1,(tx.2,y))/p.scalarMarginal Ly tx)^2)≤P^2) ∨
      p.HasEnergyMomentProduct d T Lx Ly)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hX : MemLp p.priceDerivative 2 (activeRectMeasure T Lx Ly))
    (hY : MemLp p.factorDerivative 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (n₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (q₀ : ℝ → ℝ) (cq₀ : ContDiff ℝ ∞ q₀) (pq₀ : ∀ x, 0 < q₀ x)
    (per₀ : Function.Periodic q₀ Lx) (hq₀ : marginal Ly p₀ =ᵐ[volume.restrict (Icc 0 Lx)] q₀)
    (hw : let M := p.conditionalVariance Ly d
      TestsPeriodicForward T Lx Ly p.density p₀
        (periodicGeneratorJetFluxes (p.priceFlux d M) (p.mixedFlux d M) (p.factorFlux d) (p.driftFlux d)))
    (law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl : ContinuousOn law (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p.density (t,z)))).map (normalizedTorusPoint Lx Ly))
    (h₀ : (law 0 : Measure _) =
      ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly))
    (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (hinit : p₀ =ᵐ[rectangleMeasure Lx Ly] fun z => p₂.density (0,z))
    (law₂ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl₂ : ContinuousOn law₂ (Icc 0 T))
    (hμ₂ : ∀ᵐ t ∂activeTimeMeasure T,
      (law₂ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂.density (t,z)))).map (normalizedTorusPoint Lx Ly)) :
    p.density =ᵐ[activeRectMeasure T Lx Ly] p₂.density ∧ EqOn law law₂ (Icc 0 T) := by
  obtain ⟨P,_,_,eP,_,_,_,_,had⟩ :=
    DufetelleMath.MathematicalFinance.energy_class_entropy_admissibility p d hT hx hy perX perY hd ha₀ hv₀ hv₁ hη₀ hρstar haB hV hC hπ
      hp hX hY hwx hwy np p₀ i₀ n₀ q₀ cq₀ pq₀ per₀ hq₀ hw law hl hμ h₀
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let Q := fun tx : ℝ × ℝ => marginal Ly (fun z => P.density (tx.1,z)) tx.2
  have eM : P.varianceMoment V Q=p.conditionalVariance Ly d := by
    funext w
    unfold PeriodicFisherDensity.varianceMoment PeriodicFisherDensity.varianceNumerator Q
      conditionalVariance scalarMarginal priceMarginalDensity marginal
    rw [eP]
  have hwP : TestsPeriodicForward T Lx Ly P.density p₀ (P.forwardFluxes d (P.varianceMoment V Q)) := by
    rw [eM]
    unfold PeriodicFisherDensity.forwardFluxes PeriodicFisherDensity.priceFlux
      PeriodicFisherDensity.mixedFlux PeriodicFisherDensity.factorFlux PeriodicFisherDensity.driftFlux
    rw [eP]
    exact hw
  have hlaws : ∀ᵐ t ∂activeTimeMeasure T,
      (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (P.density (t,z)))).map (normalizedTorusPoint Lx Ly) ∧
      (law₂ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂.density (t,z)))).map (normalizedTorusPoint Lx Ly) := by
    rw [eP]
    exact hμ.and hμ₂
  rw [← eP]
  exact DufetelleMath.MathematicalFinance.periodic_calibrated_weak_strong_uniqueness p₂ P hT hx hy perX perY hd hj ha₀ hv₀ hρstar
    haB hV (hC.mono (fun _ hw => hw.2)) p₀ (i₀.integrable (by norm_num)) had hwP hinit law law₂ hl hl₂ hlaws

end LSV
