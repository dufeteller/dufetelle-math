/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeFibreIdentities

/-! The exact four terms in the entropy comparison on almost every
factor fibre of a weak density. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

set_option maxHeartbeats 850000 in
/-- The factor-fibre balance (15.30), using the two conditional moments
and the Fisher representatives at zeros of the weak density. -/
theorem weak_relative_fibre_balance (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => q (tx.1,x)) tx.2
    let M := p₁.varianceMoment V q
    let mLog := p₁.varianceMomentLogDerivative V Vx q qx
    let S := fun tx => qx tx/q tx
    let n := p₁.tiltedVarianceLogDerivative V Vx
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) →
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let D := d tx.1
       let P := fun z => p₂.density (tx.1,z)
       let p := fun y => p₁.density (W y)
       let v := fun y => V (W y)
       let f₂ := fun y => partialX P (tx.2,y)/P (tx.2,y)
       let g₂ := fun y => partialY P (tx.2,y)/P (tx.2,y)
       let ℓ := fun y => Vx (W y)/v y
       let M₂ := classicalConditionalMoment D.Ly P D.V tx.2
       let m₂ := deriv (fun x => Real.log (classicalConditionalMoment D.Ly P D.V x)) tx.2
       let π := fun y => p y/q tx
       let κ := fun y => v y*p y/p₁.varianceNumerator V tx
       let κ₂ := fun y => v y*P (tx.2,y)/marginal Ly (fun z => D.V z*P z) tx.2
       let h := fun y => p₂.weakRelativePriceScore p₁ (W y)
       let g := fun y => p₂.weakRelativeFactorScore p₁ (W y)
       let a := D.a tx.2
       let A := fun y => a*v y/M tx
       let C := fun y => D.classicalMixedKernel (tx.2,y)/Real.sqrt (M tx)
       let η := D.eta
       let L₂ := fun y => f₂ y-m₂+deriv D.a tx.2/a+ℓ y+1
       let J := fun y => partialY D.classicalMixedKernel (tx.2,y)+D.classicalMixedKernel (tx.2,y)*g₂ y
       let δ := 1-M tx/M₂
       let δr := (Real.sqrt (M tx))⁻¹-(Real.sqrt M₂)⁻¹
       let f := ∫ y in Icc 0 Ly, κ y*h y
       let b := ∫ y in Icc 0 Ly, (κ y-κ₂ y)*(f₂ y+ℓ y)
       let Q := fun y => p y*(A y*(h y-f)^2+2*C y*(h y-f)*g y+(η y)^2*(g y)^2)
       let ν := volume.restrict (Icc 0 Ly)
       Integrable Q ν ∧ AEStronglyMeasurable h ν ∧
       Integrable (fun y => π y*h y) ν ∧
       Integrable (fun y => κ y*h y) ν ∧
       Integrable (fun y => κ y*(h y-f)^2) ν ∧
       Integrable (fun y => p y*A y*(h y-f)^2) ν ∧
       Integrable (fun y => p y*(η y)^2*(g y)^2) ν ∧
       (∫ y in Icc 0 Ly, p₂.weakRelativeCurrentWork p₁ M S mLog n (W y)) =
         -(∫ y in Icc 0 Ly, Q y)/2+a*q tx*b*f/2-
           a*q tx*δ/2*(∫ y in Icc 0 Ly, κ y*h y*L₂ y)-
           q tx*f*(∫ y in Icc 0 Ly, π y*C y*g y)-
           q tx*δr*(∫ y in Icc 0 Ly, π y*h y*J y)) := by
  intro V Vx q qx M mLog S n hM
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  obtain ⟨hxg,hyg,hzero⟩ := p₁.density_gradients hx hy
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hp := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p₁.nonnegative)
  have hz := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hzero)
  obtain ⟨ih2,ig2,hscores⟩ := p₂.weak_relative_score_fisher p₁ hx hy hj
  have hfib := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hscores)
  have hm := p₂.weak_relative_log_moment_derivative p₁ hx hy perY hM
  have ie (F : ℝ × (ℝ × ℝ) → ℝ) (iF : Integrable F (activeRectMeasure T Lx Ly)) :
      ∀ᵐ tx ∂activePriceMeasure T Lx, Integrable (fun y => F (tx.1,(tx.2,y))) ν :=
    (e.integrable_comp_of_integrable iF).prod_right_ae
  filter_upwards [hM,ht,hp,hz,hfib,hm,ie _ hxg.1,ie _ hxg.2.1,ie _ hyg.2.1,
    ie _ ih2,ie _ ig2,ie _ (p₁.rootPrice_L2.integrable (by norm_num)),
    ie _ (p₁.rootFactor_L2.integrable (by norm_num))]
    with tx hM ht hp hz hs hm ip ix iy ih2 ig2 iX iY
  intro W D P p v f₂ g₂ ℓ M₂ m₂ π κ κ₂ h g a A C η L₂ J δ δr f b Q
  have hq : 0 < q tx := p₂.price_pos hy tx.1 ht tx.2
  let N := p₁.varianceNumerator V tx
  have hN : 0 < N := by
    have hn : M tx*q tx=N := div_mul_cancel₀ _ hq.ne'
    rw [← hn]
    exact mul_pos hM hq
  have ip : Integrable p ν := ip
  have ih2 : Integrable (fun y => p y*(h y)^2) ν := ih2
  have ig2 : Integrable (fun y => p y*(g y)^2) ν := ig2
  have cp := (p₂.spatial_regular tx.1 ht).of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have cs : Continuous (fun y : ℝ => (tx.2,y)) := continuous_const.prodMk continuous_id
  have cP := cp.continuous.comp cs
  have f₂c : Continuous f₂ :=
    ((continuous_partialX_of_contDiff_one P cp).comp cs).div cP (fun y => (p₂.positive tx.1 ht (tx.2,y)).ne')
  have g₂c : Continuous g₂ :=
    ((continuous_partialY_of_contDiff_one P cp).comp cs).div cP (fun y => (p₂.positive tx.1 ht (tx.2,y)).ne')
  have cv : Continuous v := D.sV.continuous.comp cs
  have cℓ : Continuous ℓ := ((smooth_partialX _ D.sV).continuous.comp cs).div cv (fun y => (D.pV (tx.2,y)).ne')
  have cK := D.classicalMixedKernel_regular.1
  have cA : Continuous A := ((continuous_const (y := a)).mul cv).div_const _
  have cC : Continuous C := (cK.continuous.comp cs).div_const _
  have cη : Continuous η := D.seta.continuous
  have cL₂ : Continuous L₂ :=
    (((f₂c.sub continuous_const).add continuous_const).add cℓ).add continuous_const
  have cJ : Continuous J :=
    ((continuous_partialY_of_contDiff_one _ (cK.of_le (by norm_num))).comp cs).add
      ((cK.continuous.comp cs).mul g₂c)
  have im (C f : ℝ → ℝ) (cC : Continuous C) (iF : Integrable f ν) :
      Integrable (fun y => C y*f y) ν := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cC.continuousOn
    exact iF.bdd_mul cC.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hB)
  have hh : Integrable (fun y => p y*h y) ν := by
    refine (ix.sub (im f₂ p f₂c ip)).congr (hs.mono ?_)
    intro y hw
    change p₁.priceDerivative (W y)-f₂ y*p y=p y*h y
    calc
      _ = p₁.priceDerivative (W y)-p y*f₂ y := by ring
      _ = _ := hw.1.symm
  have hg : Integrable (fun y => p y*g y) ν := by
    refine (iy.sub (im g₂ p g₂c ip)).congr (hs.mono ?_)
    intro y hw
    change p₁.factorDerivative (W y)-g₂ y*p y=p y*g y
    calc
      _ = p₁.factorDerivative (W y)-p y*g₂ y := by ring
      _ = _ := hw.2.symm
  have iκ : Integrable κ ν := by
    refine (im _ p (cv.div_const N) ip).congr (ae_of_all _ ?_)
    intro y
    change v y/N*p y=v y*p y/N
    ring
  have κmass : (∫ y, κ y ∂ν)=1 := by
    change (∫ y, v y*p y/N ∂ν)=1
    rw [integral_div]
    exact div_self hN.ne'
  have weight : ∀ᵐ y ∂ν, q tx*π y*A y=a*q tx*κ y := by
    refine ae_of_all _ (fun y => ?_)
    change q tx*(p y/q tx)*(a*v y/(N/q tx))=a*q tx*(v y*p y/N)
    field_simp [hq.ne',hN.ne']
  have iL₂ : Integrable (fun y => κ y*h y*L₂ y) ν :=
    (im L₂ _ cL₂ hm.1).congr (ae_of_all _ (fun _ => mul_comm _ _))
  have iC : Integrable (fun y => π y*C y*g y) ν := by
    refine (im _ _ (cC.div_const (q tx)) hg).congr (ae_of_all _ ?_)
    intro y
    change C y/q tx*(p y*g y)=p y/q tx*C y*g y
    ring
  have iJ : Integrable (fun y => π y*h y*J y) ν := by
    refine (im _ _ (cJ.div_const (q tx)) hh).congr (ae_of_all _ ?_)
    intro y
    change J y/q tx*(p y*h y)=p y/q tx*h y*J y
    ring
  have iH₂ : Integrable (fun y => p y*(h y-f)^2) ν := by
    refine ((ih2.sub (hh.const_mul (2*f))).add (ip.const_mul (f^2))).congr (ae_of_all _ ?_)
    intro y
    change p y*(h y)^2-2*f*(p y*h y)+f^2*p y=p y*(h y-f)^2
    ring
  have hroot : AEMeasurable (fun y => p₁.root (W y)) ν :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable ip.aestronglyMeasurable).aemeasurable
  have hmH : AEMeasurable h ν := by
    change AEMeasurable (fun y => (2*p₁.rootPriceDerivative (W y)-p₁.root (W y)*f₂ y)/p₁.root (W y)) ν
    have hX : AEMeasurable (fun y => p₁.rootPriceDerivative (W y)) ν := iX.aemeasurable
    exact (((aemeasurable_const.mul hX).sub (hroot.mul f₂c.measurable.aemeasurable)).div hroot)
  have hmG : AEMeasurable g ν := by
    change AEMeasurable (fun y => (2*p₁.rootFactorDerivative (W y)-p₁.root (W y)*g₂ y)/p₁.root (W y)) ν
    have hY : AEMeasurable (fun y => p₁.rootFactorDerivative (W y)) ν := iY.aemeasurable
    exact (((aemeasurable_const.mul hY).sub (hroot.mul g₂c.measurable.aemeasurable)).div hroot)
  have iHG : Integrable (fun y => p y*(h y-f)*g y) ν := by
    refine ((iH₂.add ig2).div_const 2).mono'
      ((ip.aemeasurable.mul (hmH.sub aemeasurable_const)).mul hmG).aestronglyMeasurable ?_
    filter_upwards [hp] with y hp
    have hp' : 0 ≤ p y := hp
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp',Pi.add_apply]
    have hy : |h y-f| * |g y| ≤ ((h y-f)^2+(g y)^2)/2 := by
      nlinarith only [sq_nonneg (|h y-f|-|g y|),sq_abs (h y-f),sq_abs (g y)]
    have hb := mul_le_mul_of_nonneg_left hy hp'
    linarith only [hb]
  have iQ : Integrable Q ν := by
    have hh := ((im A _ cA iH₂).add ((im C _ cC iHG).const_mul 2)).add (im _ _ (cη.pow 2) ig2)
    refine hh.congr (ae_of_all _ ?_)
    intro y
    change A y*(p y*(h y-f)^2)+2*(C y*(p y*(h y-f)*g y))+(η y)^2*(p y*(g y)^2)=_
    unfold Q
    ring
  have qπ (y : ℝ) : q tx*π y=p y := mul_div_cancel₀ _ hq.ne'
  have hQ : Integrable (fun y => q tx*π y*(A y*(h y-f)^2+2*C y*(h y-f)*g y+(η y)^2*(g y)^2)) ν := by
    simpa only [qπ,Q] using iQ
  have raw := relative_fibre_balance_integrable a (q tx) b δ δr π κ A C η h g L₂ J
    iκ hm.1 hQ iL₂ iC iJ κmass weight
  change _ = -(∫ y, q tx*π y*(A y*(h y-f)^2+2*C y*(h y-f)*g y+(η y)^2*(g y)^2) ∂ν)/2+
    a*q tx*b*f/2-a*q tx*δ/2*(∫ y, κ y*h y*L₂ y ∂ν)-
    q tx*f*(∫ y, π y*C y*g y ∂ν)-q tx*δr*(∫ y, π y*h y*J y ∂ν) at raw
  simp only [qπ] at raw
  have iπh : Integrable (fun y => π y*h y) ν := by
    refine (hh.div_const (q tx)).congr (ae_of_all _ ?_)
    intro y
    change p y*h y/q tx=p y/q tx*h y
    ring
  have iκs : Integrable (fun y => κ y*(h y-f)^2) ν := by
    refine (im _ _ (cv.div_const N) iH₂).congr (ae_of_all _ ?_)
    intro y
    change v y/N*(p y*(h y-f)^2)=v y*p y/N*(h y-f)^2
    ring
  have isX : Integrable (fun y => p y*A y*(h y-f)^2) ν :=
    (im A _ cA iH₂).congr (ae_of_all _ (fun y => by ring))
  have isY : Integrable (fun y => p y*(η y)^2*(g y)^2) ν :=
    (im _ _ (cη.pow 2) ig2).congr (ae_of_all _ (fun y => by simp only [Pi.pow_apply]; ring))
  refine ⟨iQ,hmH.aestronglyMeasurable,iπh,hm.1,iκs,isX,isY,?_⟩
  rw [← raw]
  apply integral_congr_ae
  filter_upwards [hp,hz] with y hp hz
  have ht' : (W y).1 ∈ Icc 0 T := ht
  have he := p₂.weakRelativeCurrentWork_normalized p₁ M S mLog n (W y) ht'
    (perX tx.1 ht) (perY tx.1 ht) hM hp hz
  have hmean : mLog tx-m₂=f+b := hm.2.2
  change p₂.weakRelativeCurrentWork p₁ M S mLog n (W y) =
    p y*(-(A y*(h y-(mLog tx-m₂))/2+A y*δ*L₂ y/2+C y*g y+δr*J y)*h y-(η y)^2*g y^2/2) at he
  rw [he,hmean]

end LSV.ClassicalCalibratedPeriodicSolution
