/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeNormalizedCurrents
import LSV.StrongExistence.RelativeScoreIdentities
import LSV.StrongExistence.ConditionalPinsker
import Foundations.MeasureTheory.EntropyTails

/-! Marginal and mixed-current cancellations for the weak comparison. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- On a finite cylinder an L² density has integrable logarithmic
entropy relative to a positive reference with bounded logarithm. -/
theorem integrable_density_log_div_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (p Q : X → ℝ) (hp : MemLp p 2 μ) (hn : ∀ᵐ w ∂μ, 0 ≤ p w)
    (hQ : ∀ᵐ w ∂μ, 0 < Q w) (hlog : MemLp (fun w => Real.log (Q w)) ⊤ μ) :
    Integrable (fun w => p w*Real.log (p w/Q w)) μ := by
  have ip := hp.integrable (by norm_num)
  have ih := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have iE : Integrable (fun w => p w*Real.log (p w)) μ := by
    refine (entropy_parts_integrable p (fun _ => 1) 2 (by norm_num) ip
      aestronglyMeasurable_const hn (ae_of_all _ (fun _ => le_rfl)) ?_ ?_ ?_).2.2
    · simpa only [Real.rpow_two] using ih
    · simpa only [one_pow,one_mul] using ip
    · exact integrable_const _
  have il : Integrable (fun w => Real.log (Q w)*p w) μ :=
    hlog.integrable_mul (memLp_one_iff_integrable.2 ip)
  refine (iE.sub il).congr (hQ.mono ?_)
  intro w hw
  change p w*Real.log (p w)-Real.log (Q w)*p w=p w*Real.log (p w/Q w)
  by_cases hz : p w=0
  · simp [hz]
  rw [Real.log_div hz hw.ne']
  ring

end LSV

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The price-relative score has a mean determined by the difference
of the conditional densities, using the derivative of their common
price marginal. -/
theorem weak_relative_price_marginal_mean (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (hd : SmoothPeriodicCoefficientFamily d T)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let P := fun y => p₂.density (W y)
       let p := fun y => p₁.density (W y)
       let h := fun y => p₂.weakRelativePriceScore p₁ (W y)
       let f := fun y => partialX (fun z => p₂.density (tx.1,z)) (tx.2,y)/P y
       let q := p₂.price tx
       (∫ y in Icc 0 Ly, p y/q*h y)= -(∫ y in Icc 0 Ly, (p y/q-P y/q)*f y)) := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  obtain ⟨hg,_,hzero⟩ := p₁.density_gradients hx hy
  obtain ⟨hQx,_,hQ,_⟩ := p₂.periodic_price_weak_derivatives hT hx hy perX hd hj
  have hm := periodic_price_derivative_marginal hx hy _ _ _ _ hg hq hQx hQ
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hp := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p₁.nonnegative)
  have hz := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hzero)
  filter_upwards [ht,hm,hp,hz,(e.integrable_comp_of_integrable hg.1).prod_right_ae,
    (e.integrable_comp_of_integrable hg.2.1).prod_right_ae] with tx ht hm hp hz ip ig
  intro W P p h f q
  let D := fun y => p₁.priceDerivative (W y)
  let P' := fun y => partialX (fun z => p₂.density (tx.1,z)) (tx.2,y)
  have ip : Integrable p ν := ip
  have ig : Integrable D ν := ig
  have cp := (p₂.spatial_regular tx.1 ht).of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have hP₀ (y : ℝ) : P y ≠ 0 := (p₂.positive tx.1 ht (tx.2,y)).ne'
  have cs : Continuous (fun y : ℝ => (tx.2,y)) := continuous_const.prodMk continuous_id
  have cP : Continuous P := cp.continuous.comp cs
  have cP' : Continuous P' := (continuous_partialX_of_contDiff_one _ cp).comp cs
  have cf : Continuous f := cP'.div cP hP₀
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cf.continuousOn
  have ipf : Integrable (fun y => p y*f y) ν :=
    ip.mul_bdd cf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hB)
  have iPf : Integrable (fun y => P y*f y) ν := (cP.mul cf).integrableOn_Icc
  have eqP : (fun y => P y*f y)=P' := by
    funext y
    change P y*(P' y/P y)=P' y
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (hP₀ y)]
  have hP' : (∫ y, P' y ∂ν)=(∫ y, D y ∂ν) :=
    (marginal_derivative_of_contDiff_one Ly _ cp tx.2).deriv.symm.trans hm.symm
  have hs : ∀ᵐ y ∂ν, p y*h y=D y-p y*f y := by
    filter_upwards [hp,hz] with y hp hz
    exact (sqrt_weighted_relative_score (G := p₁.rootPriceDerivative (W y)) (f := f y)
      hp (fun h => (hz h).1)).2.1
  have eq₁ : (fun y => p y/q*h y) =ᵐ[ν] (fun y => (D y-p y*f y)/q) := by
    filter_upwards [hs] with y hw
    rw [div_mul_eq_mul_div,hw]
  have eq₂ : (fun y => (p y/q-P y/q)*f y) = fun y => (p y*f y-P y*f y)/q := by
    funext y
    ring
  change (∫ y, p y/q*h y ∂ν) = -(∫ y, (p y/q-P y/q)*f y ∂ν)
  rw [integral_congr_ae eq₁,eq₂,integral_div,integral_div,integral_sub ig ipf,integral_sub ipf iPf,eqP,hP']
  ring

/-- The factor-mixed remainder is the integral against the difference
of the conditional densities, as in (15.31). -/
theorem weak_relative_mixed_flux_cancellation (hx : 0 < Lx) (hy : 0 < Ly)
    (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly) (M : ℝ × ℝ → ℝ) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let D := d tx.1
       let P := fun y => p₂.density (W y)
       let p := fun y => p₁.density (W y)
       let g := fun y => p₂.weakRelativeFactorScore p₁ (W y)
       let q := p₂.price tx
       let C := fun y => D.classicalMixedKernel (tx.2,y)/Real.sqrt (M tx)
       let J := fun y => partialY D.classicalMixedKernel (tx.2,y)+D.classicalMixedKernel (tx.2,y)*
         (partialY (fun z => p₂.density (tx.1,z)) (tx.2,y)/P y)
       (∫ y in Icc 0 Ly, p y/q*C y*g y) =
         -(Real.sqrt (M tx))⁻¹*(∫ y in Icc 0 Ly, (p y/q-P y/q)*J y)) := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  obtain ⟨_,hg,hzero⟩ := p₁.density_gradients hx hy
  have hf := periodic_factor_full_weak_fibres T Lx Ly hx hy _ _ hg
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hp := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p₁.nonnegative)
  have hz := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hzero)
  filter_upwards [ht,hf,hp,hz] with tx ht hf hp hz
  intro W D P p g q C J
  let Q := fun y => partialY (fun z => p₂.density (tx.1,z)) (tx.2,y)
  let K := fun y => D.classicalMixedKernel (tx.2,y)
  let G := fun y => p₁.factorDerivative (W y)
  let c := q⁻¹*(Real.sqrt (M tx))⁻¹
  have cp := (p₂.spatial_regular tx.1 ht).of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have cs : Continuous (fun y : ℝ => (tx.2,y)) := continuous_const.prodMk continuous_id
  have cP : Continuous P := cp.continuous.comp cs
  have cQ : Continuous Q := (continuous_partialY_of_contDiff_one _ cp).comp cs
  have pP (y : ℝ) : 0 < P y := p₂.positive tx.1 ht (tx.2,y)
  have dP (y : ℝ) : HasDerivAt P (Q y) y := hasDerivAt_partialY_slice_of_contDiff_one _ cp tx.2 y
  have pper : Function.Periodic P Ly := (p₂.periodic tx.1 ht).2 tx.2
  have hk : ContDiff ℝ ∞ D.classicalMixedKernel := by
    unfold PeriodicLSVCoefficients.classicalMixedKernel
    exact (D.srho.mul (D.seta.comp contDiff_snd)).mul
      (((D.sa.comp contDiff_fst).mul D.sV).sqrt (fun z => (mul_pos (D.pa z.1) (D.pV z)).ne'))
  have sK : ContDiff ℝ ∞ K := hk.comp (contDiff_const.prodMk contDiff_id)
  have pK : Function.Periodic K Ly := by
    rw [← perY tx.1 ht]
    exact D.classicalMixedKernel_regular.2.2 tx.2
  have hcan := CommonMarginal.relative_mixed_flux_cancellation hy.le p G P Q K hf pP cP cQ dP pper sK pK
  have hdK (y : ℝ) : deriv K y = partialY D.classicalMixedKernel (tx.2,y) :=
    (smooth_slice_derivative_y _ hk tx.2 y).deriv
  simp_rw [hdK] at hcan
  change (∫ y, K y*(G y-p y*(Q y/P y)) ∂ν)=-(∫ y, (p y-P y)*J y ∂ν) at hcan
  have hs : ∀ᵐ y ∂ν, p y*g y=G y-p y*(Q y/P y) := by
    filter_upwards [hp,hz] with y hp hz
    exact (sqrt_weighted_relative_score (G := p₁.rootFactorDerivative (W y)) (f := Q y/P y)
      hp (fun h => (hz h).2)).2.1
  have eq₁ : (fun y => p y/q*C y*g y) =ᵐ[ν] fun y => c*(K y*(G y-p y*(Q y/P y))) := by
    filter_upwards [hs] with y hw
    change p y/q*(K y/Real.sqrt (M tx))*g y=_
    rw [← hw]
    unfold c
    ring
  have eq₂ : (fun y => (p y/q-P y/q)*J y) = fun y => q⁻¹*((p y-P y)*J y) := by
    funext y
    ring
  change (∫ y, p y/q*C y*g y ∂ν)=-(Real.sqrt (M tx))⁻¹*(∫ y, (p y/q-P y/q)*J y ∂ν)
  rw [integral_congr_ae eq₁,eq₂,integral_const_mul,integral_const_mul,hcan]
  unfold c
  ring

/-- Both relative Fisher energies are integrable even when the weak
density vanishes. The first-power weights recover the true weak
derivatives rather than derivatives of a logarithm at zero. -/
theorem weak_relative_score_fisher (hx : 0 < Lx) (hy : 0 < Ly)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly) :
    let μ := activeRectMeasure T Lx Ly
    let h := p₂.weakRelativePriceScore p₁
    let g := p₂.weakRelativeFactorScore p₁
    let f := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => p₂.density (w.1,z)) w.2/p₂.density w
    let k := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => p₂.density (w.1,z)) w.2/p₂.density w
    Integrable (fun w => p₁.density w*(h w)^2) μ ∧ Integrable (fun w => p₁.density w*(g w)^2) μ ∧
    ∀ᵐ w ∂μ, p₁.density w*h w=p₁.priceDerivative w-p₁.density w*f w ∧
      p₁.density w*g w=p₁.factorDerivative w-p₁.density w*k w := by
  intro μ h g f k
  let R := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let H := fun w => 2*p₁.rootPriceDerivative w-p₁.root w*f w
  let G := fun w => 2*p₁.rootFactorDerivative w-p₁.root w*k w
  have hP : ∀ w ∈ R, p₂.density w ≠ 0 := fun w hw => (p₂.positive w.1 hw.1 w.2).ne'
  have cf : ContinuousOn f R := hj.partialX.div p₂.continuous_density hP
  have ck : ContinuousOn k R := hj.partialY.div p₂.continuous_density hP
  have b (C : ℝ × (ℝ × ℝ) → ℝ) (cC : ContinuousOn C R) : MemLp C ⊤ μ :=
    memLp_top_of_continuousOn_cylinder cC
  have hH : MemLp H 2 μ := by
    have hh := (p₁.rootPrice_L2.const_mul 2).sub ((b f cf).fun_mul (r := 2) p₁.root_L2)
    convert hh using 1
    funext w
    simp only [H,Pi.sub_apply]
    ring
  have hG : MemLp G 2 μ := by
    have hh := (p₁.rootFactor_L2.const_mul 2).sub ((b k ck).fun_mul (r := 2) p₁.root_L2)
    convert hh using 1
    funext w
    simp only [G,Pi.sub_apply]
    ring
  have hH' : Integrable (fun w => (H w)^2) μ := (memLp_two_iff_integrable_sq hH.aestronglyMeasurable).mp hH
  have hG' : Integrable (fun w => (G w)^2) μ := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
  have he : ∀ᵐ w ∂μ, p₁.density w*(h w)^2=(H w)^2 ∧ p₁.density w*(g w)^2=(G w)^2 ∧
      p₁.density w*h w=p₁.priceDerivative w-p₁.density w*f w ∧
      p₁.density w*g w=p₁.factorDerivative w-p₁.density w*k w := by
    filter_upwards [p₁.nonnegative,(p₁.density_gradients hx hy).2.2] with w hw hz
    have hh := sqrt_weighted_relative_score (G := p₁.rootPriceDerivative w) (f := f w) hw (fun h => (hz h).1)
    have hg := sqrt_weighted_relative_score (G := p₁.rootFactorDerivative w) (f := k w) hw (fun h => (hz h).2)
    exact ⟨hh.2.2,hg.2.2,hh.2.1,hg.2.1⟩
  exact ⟨hH'.congr (he.mono (fun _ hw => hw.1.symm)),
    hG'.congr (he.mono (fun _ hw => hw.2.1.symm)),he.mono (fun _ hw => hw.2.2)⟩

/-- Conditional Pinsker for the actual weak and classical densities on
almost every time-price fibre. The measurable version is used only
inside Pinsker and all quantities return to the original density. -/
theorem weak_relative_fibre_pinsker (hy : 0 < Ly)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx)
    (iR : Integrable (fun w : ℝ × (ℝ × ℝ) => p₁.density w*Real.log (p₁.density w/p₂.density w))
      (activeRectMeasure T Lx Ly)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let π₁ := fun y => p₁.density (W y)/p₂.price tx
       let π₂ := fun y => p₂.density (W y)/p₂.price tx
       let K := ∫ y in Icc 0 Ly, π₁ y*Real.log (π₁ y/π₂ y)
       (∫ y in Icc 0 Ly, |π₁ y-π₂ y|)^2 ≤ 2*K ∧
       p₂.price tx*K=(∫ y in Icc 0 Ly, p₁.density (W y)*Real.log (p₁.density (W y)/p₂.density (W y)))) := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hp := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p₁.nonnegative)
  have ip := e.integrable_comp_of_integrable (p₁.density_L2.integrable (by norm_num))
  filter_upwards [ht,hq,hp,ip.prod_right_ae,(e.integrable_comp_of_integrable iR).prod_right_ae]
    with tx ht hq hp ip ir
  intro W π₁ π₂ K
  let q := p₂.price tx
  let p := fun y => p₁.density (W y)
  let P := fun y => p₂.density (W y)
  have hq₀ : 0 < q := p₂.price_pos hy tx.1 ht tx.2
  have cP : Continuous P :=
    (p₂.spatial_regular tx.1 ht).continuous.comp (continuous_const.prodMk continuous_id)
  have cπ₂ : Continuous π₂ := cP.div_const _
  have i₁ : Integrable π₁ ν := (show Integrable p ν from ip).div_const _
  have i₂ : Integrable π₂ ν := cπ₂.integrableOn_Icc
  have hπ₁ : ∀ᵐ y ∂ν, 0 ≤ π₁ y := hp.mono (fun _ hw => div_nonneg hw hq₀.le)
  have hπ₂ (y : ℝ) : 0 < π₂ y := div_pos (p₂.positive tx.1 ht (tx.2,y)) hq₀
  have m₁ : (∫ y, π₁ y ∂ν)=1 := by
    change (∫ y, p y/q ∂ν)=1
    rw [integral_div]
    change (∫ y, p y ∂ν)=q at hq
    rw [hq,div_self hq₀.ne']
  have m₂ : (∫ y, π₂ y ∂ν)=1 := by
    change (∫ y, P y/q ∂ν)=1
    rw [integral_div]
    exact div_self hq₀.ne'
  have eK (y : ℝ) : π₁ y*Real.log (π₁ y/π₂ y)=p y*Real.log (p y/P y)/q := by
    change p y/q*Real.log ((p y/q)/(P y/q))=_
    rw [div_div_div_cancel_right₀ hq₀.ne' _ _]
    ring
  have iK : Integrable (fun y => π₁ y*Real.log (π₁ y/π₂ y)) ν :=
    ((show Integrable (fun y => p y*Real.log (p y/P y)) ν from ir).div_const q).congr
      (ae_of_all _ (fun y => (eK y).symm))
  let u := i₁.aemeasurable.mk π₁
  have eu : π₁ =ᵐ[ν] u := i₁.aemeasurable.ae_eq_mk
  have iu : Integrable u ν := i₁.congr eu
  have pu : ∀ᵐ y ∂ν, 0 ≤ u y := by
    filter_upwards [hπ₁,eu] with y hp he
    exact he ▸ hp
  have mu : (∫ y, u y ∂ν)=1 := (integral_congr_ae eu.symm).trans m₁
  have er : (fun y => π₁ y*Real.log (π₁ y/π₂ y)) =ᵐ[ν] fun y => u y*Real.log (u y/π₂ y) :=
    eu.mono (fun y hy' => congrArg (fun x => x*Real.log (x/π₂ y)) hy')
  have ez : (fun y => |π₁ y-π₂ y|) =ᵐ[ν] fun y => |u y-π₂ y| :=
    eu.mono (fun y hy' => congrArg (fun x => |x-π₂ y|) hy')
  refine ⟨?_,?_⟩
  · have hh := CommonMarginal.conditional_pinsker u π₂ i₁.aemeasurable.measurable_mk cπ₂.measurable
      iu i₂ pu (ae_of_all _ hπ₂) mu m₂ (iK.congr er)
    change (∫ y, |π₁ y-π₂ y| ∂ν)^2 ≤ 2*(∫ y, π₁ y*Real.log (π₁ y/π₂ y) ∂ν)
    rwa [integral_congr_ae ez,integral_congr_ae er]
  · change q*(∫ y, π₁ y*Real.log (π₁ y/π₂ y) ∂ν)=(∫ y, p y*Real.log (p y/P y) ∂ν)
    simp_rw [eK]
    rw [integral_div,← mul_div_assoc,mul_div_cancel_left₀ _ hq₀.ne']

/-- The conditional entropy and the relative entropy of the weak density
are integrable on the full cylinder under the book's L² assumption. -/
theorem weak_relative_entropy_integrable (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 < Ly) :
    let μ := activeRectMeasure T Lx Ly
    Integrable (fun w => p₁.density w*Real.log (p₁.density w/p₂.price (w.1,w.2.1))) μ ∧
    Integrable (fun w => p₁.density w*Real.log (p₁.density w/p₂.density w)) μ := by
  intro μ
  let Q := fun w : ℝ × (ℝ × ℝ) => p₂.price (w.1,w.2.1)
  let R := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have hQ (w : ℝ × (ℝ × ℝ)) (hw : w ∈ R) : 0 < Q w := p₂.price_pos hy w.1 hw.1 w.2.1
  have hP (w : ℝ × (ℝ × ℝ)) (hw : w ∈ R) : 0 < p₂.density w := p₂.positive w.1 hw.1 w.2
  have cQ : ContinuousOn Q R := (continuousOn_marginal_cylinder hT hx hy.le _ p₂.continuous_density).comp
    (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ hw => ⟨hw.1,hw.2.1⟩)
  have cp := p₂.continuous_density
  have he := active_rect_ae_cylinder T Lx Ly
  exact ⟨integrable_density_log_div_of_memLp_two _ _ p₁.density_L2 p₁.nonnegative
      (he.mono hQ) (memLp_top_of_continuousOn_cylinder (cQ.log (fun w hw => (hQ w hw).ne'))),
    integrable_density_log_div_of_memLp_two _ _ p₁.density_L2 p₁.nonnegative
      (he.mono hP) (memLp_top_of_continuousOn_cylinder (cp.log (fun w hw => (hP w hw).ne')))⟩

end LSV.ClassicalCalibratedPeriodicSolution
