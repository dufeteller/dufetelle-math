/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeFibreBalance
import LSV.StrongExistence.RelativeComparisonBound
import LSV.StrongExistence.ClassicalRelativeRemainders

/-! Absorption against the relative entropy on each price fibre. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

set_option maxHeartbeats 1300000 in
/-- The dissipative estimate for the actual weak comparison. It gives
the upper bound on the rate using (15.32) even on fibres where the weak
density vanishes on a subset. -/
theorem weak_relative_fibre_rate (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ᵐ tx ∂activePriceMeasure T Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => q (tx.1,x)) tx.2
    let M := p₁.varianceMoment V q
    let mLog := p₁.varianceMomentLogDerivative V Vx q qx
    let S := fun tx => qx tx/q tx
    let n := p₁.tiltedVarianceLogDerivative V Vx
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       (∫ y in Icc 0 Ly, p₂.weakRelativeCurrentWork p₁ M S mLog n (W y)) ≤
         C*(p₂.relativeComparisonBound tx.1)^2*
           (∫ y in Icc 0 Ly, p₁.density (W y)*Real.log (p₁.density (W y)/p₂.density (W y)))) := by
  intro V Vx q qx M mLog S n
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let α := 1-ρstar
  let D₀ := 6+|a₁|+|2*v₁/v₀|+Real.sqrt (v₁/v₀)+|v₁/(2*v₀*Real.sqrt v₀)|+|(Real.sqrt v₀)⁻¹|
  let K₀ := (D₀^2/2+D₀^3/2+D₀)*(1+D₀)+D₀*(1+2*D₀)
  let C₀ := 8*(K₀+K₀^2/(α*a₀))
  have hα : 0 < α := sub_pos.mpr hρstar
  have hD₀ : 6 ≤ D₀ := by
    unfold D₀
    linarith only [abs_nonneg a₁,abs_nonneg (2*v₁/v₀),Real.sqrt_nonneg (v₁/v₀),
      abs_nonneg (v₁/(2*v₀*Real.sqrt v₀)),abs_nonneg ((Real.sqrt v₀)⁻¹)]
  have hK₀ : 0 ≤ K₀ := by
    have h : 0 ≤ D₀ := by linarith
    unfold K₀
    positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hDT : 2*v₁/v₀ ≤ D₀ := by
    dsimp only [D₀]
    linarith only [le_abs_self (2*v₁/v₀),abs_nonneg a₁,Real.sqrt_nonneg (v₁/v₀),
      abs_nonneg (v₁/(2*v₀*Real.sqrt v₀)),abs_nonneg ((Real.sqrt v₀)⁻¹)]
  have hDS : Real.sqrt (v₁/v₀) ≤ D₀ := by
    unfold D₀
    linarith only [abs_nonneg a₁,abs_nonneg (2*v₁/v₀),
      abs_nonneg (v₁/(2*v₀*Real.sqrt v₀)),abs_nonneg ((Real.sqrt v₀)⁻¹)]
  have hDR : v₁/(2*v₀*Real.sqrt v₀) ≤ D₀ := by
    dsimp only [D₀]
    linarith only [le_abs_self (v₁/(2*v₀*Real.sqrt v₀)),abs_nonneg a₁,abs_nonneg (2*v₁/v₀),
      Real.sqrt_nonneg (v₁/v₀),abs_nonneg ((Real.sqrt v₀)⁻¹)]
  have hDI : (Real.sqrt v₀)⁻¹ ≤ D₀ := by
    dsimp only [D₀]
    linarith only [le_abs_self ((Real.sqrt v₀)⁻¹),abs_nonneg a₁,abs_nonneg (2*v₁/v₀),
      Real.sqrt_nonneg (v₁/v₀),abs_nonneg (v₁/(2*v₀*Real.sqrt v₀))]
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx ∈ Icc 0 T ×ˢ Icc 0 Lx :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have cq : ContinuousOn q (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT.le hx.le hy.le _ p₂.continuous_density
  obtain ⟨w,hw,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (nonempty_Icc.mpr hT.le |>.prod (nonempty_Icc.mpr hx.le)) cq
  have hq₀ : 0 < q w := p₂.price_pos hy w.1 hw.1 w.2
  have vI : Integrable (fun w => V w*p₁.density w) (activeRectMeasure T Lx Ly) :=
    integrable_cylinder_continuousOn_mul
      (hd.variance.continuousOn.mono (fun _ hz => ⟨hz.1,mem_univ _⟩))
      (p₁.density_L2.integrable (by norm_num))
  have hMbound := p₁.varianceMoment_mem_Icc V q hq₀ (ht.mono (fun _ hw => hmin hw)) hq hv vI
  have hM : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx :=
    hMbound.mono (fun _ hw => hv₀.trans_le hw.1)
  have iR := (p₂.weak_relative_entropy_integrable p₁ hT.le hx.le hy).2
  have hPinsker := p₂.weak_relative_fibre_pinsker p₁ hy hq iR
  have hbal := p₂.weak_relative_fibre_balance p₁ hx hy perX perY hj hM
  have hmix := p₂.weak_relative_mixed_flux_cancellation p₁ hx hy perY M
  have hmean := p₂.weak_relative_price_marginal_mean p₁ hT hx hy perX hd hj hq
  have hV := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hv)
  have hRho := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hρ)
  have hNonneg := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p₁.nonnegative)
  have ip := (e.integrable_comp_of_integrable (p₁.density_L2.integrable (by norm_num))).prod_right_ae
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [ht,ha,hM,hq,hV,hRho,hNonneg,ip,hPinsker,hbal,hmix,hmean] with
    tx ht ha hm hq' hV hρ hp ip hPin hBal hMix hMean
  let W := fun y : ℝ => (tx.1,(tx.2,y))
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
  let π₂ := fun y => P (tx.2,y)/q tx
  let κ := fun y => v y*p y/p₁.varianceNumerator V tx
  let N₂ := marginal Ly (fun z => D.V z*P z) tx.2
  let κ₂ := fun y => v y*P (tx.2,y)/N₂
  let h := fun y => p₂.weakRelativePriceScore p₁ (W y)
  let g := fun y => p₂.weakRelativeFactorScore p₁ (W y)
  let a := D.a tx.2
  let A := fun y => a*v y/M tx
  let C := fun y => D.classicalMixedKernel (tx.2,y)/Real.sqrt (M tx)
  let η := D.eta
  let L₀ := fun y => f₂ y+ℓ y
  let L₂ := fun y => f₂ y-m₂+deriv D.a tx.2/a+ℓ y+1
  let J := fun y => partialY D.classicalMixedKernel (tx.2,y)+D.classicalMixedKernel (tx.2,y)*g₂ y
  let δ := 1-M tx/M₂
  let δr := (Real.sqrt (M tx))⁻¹-(Real.sqrt M₂)⁻¹
  let f := ∫ y, κ y*h y ∂ν
  let b := ∫ y, (κ y-κ₂ y)*L₀ y ∂ν
  let E := ∫ y, κ y*(h y-f)^2 ∂ν
  let ζ := ∫ y, |π y-π₂ y| ∂ν
  let K := ∫ y, π y*Real.log (π y/π₂ y) ∂ν
  let Q := fun y => p y*(A y*(h y-f)^2+2*C y*(h y-f)*g y+(η y)^2*(g y)^2)
  let Rₑ := a*q tx*b*f/2-a*q tx*δ/2*(∫ y, κ y*h y*L₂ y ∂ν)-
    q tx*f*(∫ y, π y*C y*g y ∂ν)-q tx*δr*(∫ y, π y*h y*J y ∂ν)
  let B := 2*p₂.relativeComparisonBound tx.1
  have hqb : 0 < q tx := p₂.price_pos hy tx.1 ht.1 tx.2
  have ip : Integrable p ν := ip
  have iπ : Integrable π ν := ip.div_const (q tx)
  have cp := p₂.spatial_regular tx.1 ht.1
  have hpp := p₂.positive tx.1 ht.1
  have perP : PeriodicXY P D.Lx D.Ly := by
    change PeriodicXY P (d tx.1).Lx (d tx.1).Ly
    rw [perX tx.1 ht.1,perY tx.1 ht.1]
    exact p₂.periodic tx.1 ht.1
  have cs : Continuous (fun y : ℝ => (tx.2,y)) := continuous_const.prodMk continuous_id
  have cP := cp.continuous.comp cs
  have cπ₂ : Continuous π₂ := cP.div_const _
  have iπ₂ : Integrable π₂ ν := cπ₂.integrableOn_Icc
  have pπ : 0 ≤ᵐ[ν] π := hp.mono (fun _ hw => div_nonneg hw hqb.le)
  have pπ₂ : 0 ≤ᵐ[ν] π₂ := ae_of_all _ (fun y => div_nonneg (hpp (tx.2,y)).le hqb.le)
  have mπ : (∫ y, π y ∂ν)=1 := by
    change (∫ y, p y/q tx ∂ν)=1
    rw [integral_div]
    change (∫ y, p y ∂ν)=q tx at hq'
    rw [hq',div_self hqb.ne']
  have mπ₂ : (∫ y, π₂ y ∂ν)=1 := by
    change (∫ y, P (tx.2,y)/q tx ∂ν)=1
    rw [integral_div]
    exact div_self hqb.ne'
  have cp1 := cp.of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have f₂c : Continuous f₂ :=
    ((continuous_partialX_of_contDiff_one P cp1).comp cs).div cP (fun y => (hpp (tx.2,y)).ne')
  have g₂c : Continuous g₂ :=
    ((continuous_partialY_of_contDiff_one P cp1).comp cs).div cP (fun y => (hpp (tx.2,y)).ne')
  have cv : Continuous v := D.sV.continuous.comp cs
  have cℓ : Continuous ℓ := ((smooth_partialX _ D.sV).continuous.comp cs).div cv (fun y => (D.pV (tx.2,y)).ne')
  have cL₀ : Continuous L₀ := f₂c.add cℓ
  have cL₂ : Continuous L₂ :=
    (((f₂c.sub continuous_const).add continuous_const).add cℓ).add continuous_const
  have cK := D.classicalMixedKernel_regular.1
  have cJ : Continuous J := ((continuous_partialY_of_contDiff_one _ (cK.of_le (by norm_num))).comp cs).add
    ((cK.continuous.comp cs).mul g₂c)
  obtain ⟨hB,hf,hl,hax,hJ⟩ := (p₂.relativeComparisonBound_regular hT hx.le hy.le hd hj).2 tx.1 ht.1
  have hB₀ : 1 ≤ B := by unfold B; linarith
  have hb₀ : ∀ y ∈ Icc 0 Ly, |L₀ y| ≤ B := by
    intro y hy'
    have hf' : |f₂ y| ≤ p₂.relativeComparisonBound tx.1 := hf (tx.2,y) ⟨ht.2,hy'⟩
    have hl' : |ℓ y| ≤ p₂.relativeComparisonBound tx.1 := hl (tx.2,y) ⟨ht.2,hy'⟩
    exact (abs_add_le _ _).trans (by unfold B; linarith only [hf',hl'])

  have hBB : p₂.relativeComparisonBound tx.1 ≤ B := by unfold B; linarith
  let PP : ClassicalRelativePair D := ⟨P,P,cp,cp,hpp,hpp,perP,perP,rfl⟩
  have hb₂ : ∀ y ∈ Icc 0 Ly, |L₂ y| ≤ D₀*B := by
    intro y hy'
    have hLy : D.Ly=Ly := perY tx.1 ht.1
    have hh := PP.comparison_drift_bound tx.2 B hB₀
      (fun z hz => (hf (tx.2,z) ⟨ht.2,hLy ▸ hz⟩).trans hBB)
      (fun z hz => (hl (tx.2,z) ⟨ht.2,hLy ▸ hz⟩).trans hBB)
      (fun z hz => hb₀ z (hLy ▸ hz)) ((hax tx.2 ht.2).trans hBB) y (hLy.symm ▸ hy')
    exact hh.trans (mul_le_mul_of_nonneg_right hD₀ (by linarith))
  have bJ : ∀ y ∈ Icc 0 Ly, |J y| ≤ B := fun y hy' => (hJ (tx.2,y) ⟨ht.2,hy'⟩).trans hBB
  have hiL₀ : ∀ᵐ y ∂ν, ‖L₀ y‖ ≤ B :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy' => by rw [Real.norm_eq_abs]; exact hb₀ y hy')
  have hiL₂ : ∀ᵐ y ∂ν, ‖L₂ y‖ ≤ D₀*B :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy' => by rw [Real.norm_eq_abs]; exact hb₂ y hy')
  have hiJ : ∀ᵐ y ∂ν, ‖J y‖ ≤ B :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy' => by rw [Real.norm_eq_abs]; exact bJ y hy')
  have hiMean : |∫ y, π y*h y ∂ν| ≤ B*ζ := by
    change (∫ y, π y*h y ∂ν)=-(∫ y, (π y-π₂ y)*f₂ y ∂ν) at hMean
    rw [hMean,abs_neg]
    exact CommonMarginal.abs_integral_mul_bounded (π-π₂) f₂ B (iπ.sub iπ₂) f₂c.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono (fun y hy' => by
        rw [Real.norm_eq_abs]; exact (hf (tx.2,y) ⟨ht.2,hy'⟩).trans hBB))
  have hM₁int : (∫ y, v y*π y ∂ν)=M tx := by
    have he (y : ℝ) : v y*π y=v y*p y/q tx := by change v y*(p y/q tx)=_; ring
    simp_rw [he,integral_div]
    rfl
  have hM₂int : (∫ y, v y*π₂ y ∂ν)=M₂ := by
    have he (y : ℝ) : v y*π₂ y=v y*P (tx.2,y)/q tx := by change v y*(P (tx.2,y)/q tx)=_; ring
    simp_rw [he,integral_div]
    change N₂/q tx=classicalConditionalMoment (d tx.1).Ly P D.V tx.2
    rw [perY tx.1 ht.1]
    rfl
  have hM₂ : 0 < M₂ := (classicalConditionalMoment_regular D.Lx D.Ly D.hLy P D.V cp
    (D.sV.of_le (by simp)) hpp D.pV perP D.per_V).2.2 tx.2
  have hκ (y : ℝ) : v y*π y/M tx=κ y := by
    change v y*(p y/q tx)/(p₁.varianceNumerator V tx/q tx)=_
    rw [← mul_div_assoc,div_div_div_cancel_right₀ hqb.ne']
  have hκ₂ (y : ℝ) : v y*π₂ y/M₂=κ₂ y := by
    have hM₂' : M₂=N₂/q tx := by
      change classicalConditionalMoment (d tx.1).Ly P D.V tx.2=N₂/q tx
      rw [perY tx.1 ht.1]
      rfl
    rw [hM₂']
    change v y*(P (tx.2,y)/q tx)/(N₂/q tx)=_
    rw [← mul_div_assoc,div_div_div_cancel_right₀ hqb.ne']
  obtain ⟨iQ,ih,iπh,iκh,iκs,isX,isY,hBal⟩ := hBal
  have iκh' : Integrable (fun y => (v y*π y/(∫ z, v z*π z ∂ν))*h y) ν := by
    simpa only [hM₁int,hκ] using iκh
  have iκs' : let κ₁ := fun y => v y*π y/(∫ z, v z*π z ∂ν)
      let c := ∫ y, κ₁ y*h y ∂ν
      Integrable (fun y => κ₁ y*(h y-c)^2) ν := by
    dsimp only
    simpa only [hM₁int,hκ] using iκs
  have had : a ≤ D₀ := (show a ≤ a₁ from ha.2).trans (by
    dsimp only [D₀]
    linarith only [le_abs_self a₁,abs_nonneg (2*v₁/v₀),Real.sqrt_nonneg (v₁/v₀),
      abs_nonneg (v₁/(2*v₀*Real.sqrt v₀)),abs_nonneg ((Real.sqrt v₀)⁻¹)])
  have hrem := CommonMarginal.relative_fibre_remainders_estimate a (q tx) D₀ B v₀ v₁ v π π₂ h L₀ L₂ J
    ((show a₀ ≤ a from ha.1).trans' ha₀.le) hqb.le (by linarith) had (by linarith)
    hv₀ hDT hDS hDR hDI cv.aestronglyMeasurable hV iπ iπ₂ pπ pπ₂ mπ mπ₂ ih
    cL₀.aestronglyMeasurable cL₂.aestronglyMeasurable cJ.aestronglyMeasurable
    hiL₀ hiL₂ hiJ iπh hiMean iκh' iκs'
  dsimp only at hrem
  simp only [hM₁int,hM₂int,hκ,hκ₂] at hrem
  change (∫ y, π y*C y*g y ∂ν)=-(Real.sqrt (M tx))⁻¹*(∫ y, (π y-π₂ y)*J y ∂ν) at hMix
  have hr : 0 ≤ E ∧ Rₑ ≤ K₀*q tx*(B*ζ*Real.sqrt E+B^2*ζ^2) := by
    unfold Rₑ
    rw [hMix]
    refine ⟨hrem.1,?_⟩
    convert hrem.2 using 1
    unfold δ δr b f
    ring
  have hPins : ζ^2 ≤ 2*K ∧ q tx*K=(∫ y, p y*Real.log (p y/P (tx.2,y)) ∂ν) := hPin
  have habs := relative_entropy_fibre_absorption (B := B) ha₀ ha.1 hα hqb.le hK₀ hr.1 hPins.1
  have iXY : Integrable (fun y => p y*A y*(h y-f)^2+p y*(η y)^2*(g y)^2) ν := isX.add isY
  have hQ : α*(a*q tx*E+(∫ y, p y*(η y)^2*(g y)^2 ∂ν)) ≤ (∫ y, Q y ∂ν) := by
    have hle := integral_mono_ae (iXY.const_mul α) iQ (by
      filter_upwards [hρ,hp] with y hρ' hp'
      let u := Real.sqrt (A y)*(h y-f)
      let w := η y*g y
      have hA : 0 < A y := div_pos (mul_pos (D.pa tx.2) (D.pV (tx.2,y))) hm
      have hC : C y=D.rho (tx.2,y)*η y*Real.sqrt (A y) := by
        unfold C A a
        change D.rho (tx.2,y)*η y*Real.sqrt (D.a tx.2*v y)/Real.sqrt (M tx) = _
        rw [Real.sqrt_div (mul_pos (D.pa tx.2) (D.pV (tx.2,y))).le]
        ring
      have he := mul_le_mul_of_nonneg_left (correlation_coercivity_uniform (D.rho (tx.2,y)) ρstar u w hρ')
        (show 0 ≤ p y from hp')
      have eu : u^2=A y*(h y-f)^2 := by rw [show u=Real.sqrt (A y)*(h y-f) from rfl,mul_pow,Real.sq_sqrt hA.le]
      have ew : w^2=(η y)^2*(g y)^2 := mul_pow _ _ 2
      have hcross : 2*D.rho (tx.2,y)*u*w=2*C y*(h y-f)*g y := by rw [hC]; dsimp only [u,w]; ring
      rw [eu,ew,hcross] at he
      change α*(p y*A y*(h y-f)^2+p y*(η y)^2*(g y)^2) ≤ Q y
      unfold Q
      linarith only [he])
    rw [integral_const_mul,integral_add isX isY] at hle
    have heq : (∫ y, p y*A y*(h y-f)^2 ∂ν)=a*q tx*E := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ (fun y => ?_)
      change p y*(a*v y/(p₁.varianceNumerator V tx/q tx))*(h y-f)^2=
        a*q tx*(v y*p y/p₁.varianceNumerator V tx*(h y-f)^2)
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    rw [heq] at hle
    exact hle
  have hY₀ : 0 ≤ ∫ y, p y*(η y)^2*(g y)^2 ∂ν :=
    integral_nonneg_of_ae (hp.mono (fun _ hy => mul_nonneg (mul_nonneg hy (sq_nonneg _)) (sq_nonneg _)))
  have hX₀ : 0 ≤ a*q tx*E :=
    mul_nonneg (mul_nonneg (ha₀.le.trans ha.1) hqb.le) hr.1
  have hweak : (∫ y, p₂.weakRelativeCurrentWork p₁ M S mLog n (W y) ∂ν)=
      -(∫ y, Q y ∂ν)/2+Rₑ := by
    have hh : (∫ y, p₂.weakRelativeCurrentWork p₁ M S mLog n (W y) ∂ν)=
      -(∫ y, Q y ∂ν)/2+a*q tx*b*f/2-a*q tx*δ/2*(∫ y, κ y*h y*L₂ y ∂ν)-
        q tx*f*(∫ y, π y*C y*g y ∂ν)-q tx*δr*(∫ y, π y*h y*J y ∂ν) := hBal
    rw [hh]
    unfold Rₑ
    ring
  change (∫ y, p₂.weakRelativeCurrentWork p₁ M S mLog n (W y) ∂ν) ≤
    C₀*(p₂.relativeComparisonBound tx.1)^2*(∫ y, p y*Real.log (p y/P (tx.2,y)) ∂ν)
  rw [hweak,← hPins.2]
  have hCeq : 2*(K₀+K₀^2/(α*a₀))*q tx*B^2*K =
      C₀*(p₂.relativeComparisonBound tx.1)^2*(q tx*K) := by unfold C₀ B; ring
  rw [hCeq] at habs
  let X := a*q tx*E
  let Y := ∫ y, p y*(η y)^2*(g y)^2 ∂ν
  let Z := ∫ y, Q y ∂ν
  let U := C₀*(p₂.relativeComparisonBound tx.1)^2*(q tx*K)
  change α*(X+Y) ≤ Z at hQ
  change _ ≤ α/4*X+U at habs
  change -Z/2+Rₑ ≤ U
  have hn : 0 ≤ α/4*X+α/2*Y := add_nonneg
    (mul_nonneg (by positivity) hX₀) (mul_nonneg (by positivity) hY₀)
  calc
    _ ≤ -(α*(X+Y))/2+(α/4*X+U) := by
      exact add_le_add (by linarith only [hQ]) (hr.2.trans habs)
    _ = U-(α/4*X+α/2*Y) := by ring
    _ ≤ _ := sub_le_self _ hn

end LSV.ClassicalCalibratedPeriodicSolution
