/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeLogCurrentTest

/-! Initial-boundary relative entropy for the calibrated weak currents. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV

/-- Subtracting the comparison pairing commutes with the time test of
the relative entropy. The boundary calculation uses the initial density. -/
theorem conditional_entropy_time_test_sub_log_pairing {U Z : Type*}
    [MeasurableSpace U] [MeasurableSpace Z] {τ : Measure U} {ν : Measure Z} [SFinite τ] [SFinite ν]
    (p P q : U × Z → ℝ) (β : U → ℝ)
    (hP : ∀ᵐ w ∂τ.prod ν, 0 < P w) (hq : ∀ᵐ w ∂τ.prod ν, 0 < q w)
    (iE : Integrable (fun w => β w.1*(p w*Real.log (p w/q w))) (τ.prod ν))
    (iL : Integrable (fun w => β w.1*(p w*(Real.log (P w)-Real.log (q w)))) (τ.prod ν)) :
    (∫ t, β t*(∫ z, p (t,z)*Real.log (p (t,z)/P (t,z)) ∂ν) ∂τ) =
      (∫ t, β t*(∫ z, p (t,z)*Real.log (p (t,z)/q (t,z)) ∂ν) ∂τ) -
        ∫ w, β w.1*(p w*(Real.log (P w)-Real.log (q w))) ∂τ.prod ν := by
  let R := fun w => β w.1*(p w*Real.log (p w/P w))
  let E := fun w => β w.1*(p w*Real.log (p w/q w))
  let L := fun w => β w.1*(p w*(Real.log (P w)-Real.log (q w)))
  have he : R =ᵐ[τ.prod ν] fun w => E w-L w := by
    filter_upwards [hP,hq] with w hP hq
    unfold R E L
    by_cases hz : p w=0
    · simp [hz]
    rw [Real.log_div hz hP.ne',Real.log_div hz hq.ne']
    ring
  have ir : Integrable R (τ.prod ν) := (iE.sub iL).congr he.symm
  have hr : (∫ w, R w ∂τ.prod ν) =
      ∫ t, β t*(∫ z, p (t,z)*Real.log (p (t,z)/P (t,z)) ∂ν) ∂τ := by
    rw [integral_prod _ ir]
    simp only [R,integral_const_mul]
  have hE : (∫ w, E w ∂τ.prod ν) =
      ∫ t, β t*(∫ z, p (t,z)*Real.log (p (t,z)/q (t,z)) ∂ν) ∂τ := by
    rw [integral_prod _ iE]
    simp only [E,integral_const_mul]
  rw [← hr,← hE,integral_congr_ae he,integral_sub iE iL]

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The relative entropy rate written with the full weak currents
and the classical currents per unit density. All gradients are
weighted by the square root of the weak density. -/
def weakRelativeCurrentWork (M S mLog n : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let tx := (w.1,w.2.1)
  let r := p₁.root w
  let σ := PeriodicFisherDensity.entropyVolatility d M w
  let η := (d w.1).eta w.2.2
  let c := PeriodicFisherDensity.entropyScalar d S tx
  let A := p₁.entropyPriceField d M S mLog n w
  let B := p₁.entropyFactorField d w
  let F := p₁.entropyPriceSource d M S n w
  let Z := p₁.entropyFactorSource d w
  let P := fun z => p₂.density (w.1,z)
  let H := 2*p₁.rootPriceDerivative w-r*(partialX P w.2/P w.2)
  let G := 2*p₁.rootFactorDerivative w-r*(partialY P w.2/P w.2)
  let J := σ*(A/2+(d w.1).rho w.2*B-F)+r*(d w.1).a w.2.1*c/2
  let K := η*(B/2-Z)
  let j₂ := (d w.1).classicalXCurrent P w.2/P w.2
  let k₂ := (d w.1).classicalYCurrent P w.2/P w.2
  (-(J-r*j₂)*H-(K-r*k₂)*G)

/-- The spatial derivatives of the logarithmic test are the classical
scores with the common scalar score subtracted in the price direction. -/
theorem partial_conditionalLog (hy : 0 < Ly) (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T) :
    let P := fun z => p₂.density (w.1,z)
    let q := fun x => p₂.price (w.1,x)
    partialX (fun z => p₂.conditionalLog (w.1,z)) w.2 =
      partialX P w.2/P w.2-deriv q w.2.1/q w.2.1 ∧
    partialY (fun z => p₂.conditionalLog (w.1,z)) w.2 = partialY P w.2/P w.2 := by
  intro P q
  have pP := (p₂.positive w.1 ht w.2).ne'
  have pq := (p₂.price_pos hy w.1 ht w.2.1).ne'
  have cP := (p₂.spatial_regular w.1 ht).of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have cq : ContDiff ℝ 1 q :=
    (marginal_contDiff_two Ly _ (p₂.spatial_regular w.1 ht)).of_le (by norm_num)
  have hx := ((hasDerivAt_partialX_slice_of_contDiff_one _ cP w.2.1 w.2.2).log pP).sub
    (((cq.differentiable (by simp) w.2.1).hasDerivAt).log pq)
  have hy' := ((hasDerivAt_partialY_slice_of_contDiff_one _ cP w.2.1 w.2.2).log pP).sub
    (hasDerivAt_const w.2.2 (Real.log (q w.2.1)))
  have c := (p₂.conditionalLog_regular hy w.1 ht).1.of_le (show (1:ℕ∞ω)≤2 by norm_num)
  exact ⟨(hasDerivAt_partialX_slice_of_contDiff_one _ c w.2.1 w.2.2).unique hx,
    ((hasDerivAt_partialY_slice_of_contDiff_one _ c w.2.1 w.2.2).unique hy').trans (sub_zero _)⟩

/-- The entropy sources and the two logarithmic tests together give the
relative current work after cancellation of the scalar marginal terms. -/
theorem weakRelativeCurrentWork_integral (hT : 0 < T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (M mLog n : ℝ × ℝ → ℝ) (β : ℝ → ℝ) (cβ : Continuous β) :
    let S := fun tx : ℝ × ℝ => deriv (fun x => p₂.price (tx.1,x)) tx.2/p₂.price tx
    let r := p₁.root
    let σ := PeriodicFisherDensity.entropyVolatility d M
    let A := p₁.entropyPriceField d M S mLog n
    let B := p₁.entropyFactorField d
    let F := p₁.entropyPriceSource d M S n
    let Z := p₁.entropyFactorSource d
    let J₁ := p₁.priceCurrent d M mLog
    let K₁ := p₁.factorCurrent d
    let P := p₂.density
    let H := fun w : ℝ × (ℝ × ℝ) => 2*p₁.rootPriceDerivative w-
      r w*(partialX (fun z => P (w.1,z)) w.2/P w)
    let G := fun w : ℝ × (ℝ × ℝ) => 2*p₁.rootFactorDerivative w-
      r w*(partialY (fun z => P (w.1,z)) w.2/P w)
    let j₂ := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalXCurrent (fun z => P (w.1,z)) w.2/P w
    let k₂ := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalYCurrent (fun z => P (w.1,z)) w.2/P w
    let Fx := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => p₂.conditionalLog (w.1,z)) w.2
    let Fy := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => p₂.conditionalLog (w.1,z)) w.2
    let Corr := fun w : ℝ × (ℝ × ℝ) =>
      (mLog (w.1,w.2.1)-n (w.1,w.2.1))*J₁ w+
        (d w.1).a w.2.1*PeriodicFisherDensity.entropyScalar d S (w.1,w.2.1)/2*(r w*(A w/σ w))
    let μ := activeRectMeasure T Lx Ly
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) →
    MemLp σ ∞ μ → MemLp A 2 μ → MemLp B 2 μ → MemLp F 2 μ → MemLp Z 2 μ →
    (∀ᵐ tx ∂activePriceMeasure T Lx, (∫ y in Icc 0 Ly, Corr (tx.1,(tx.2,y)))=0) →
    Integrable (fun w => β w.1*p₂.weakRelativeCurrentWork p₁ M S mLog n w) μ ∧
    (-(∫ w, β w.1*((A w)^2+2*(d w.1).rho w.2*A w*B w+(B w)^2) ∂μ)/2+
      (∫ w, β w.1*(A w*F w+B w*Z w) ∂μ)+
      (∫ w, β w.1*Fx w*J₁ w+β w.1*Fy w*K₁ w ∂μ)+
      (∫ w, β w.1*(r w*(H w*j₂ w+G w*k₂ w)) ∂μ) =
      ∫ w, β w.1*p₂.weakRelativeCurrentWork p₁ M S mLog n w ∂μ) := by
  intro S r σ A B F Z J₁ K₁ P H G j₂ k₂ Fx Fy Corr μ hm bσ iA iB iF iZ hc
  let R := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let a := fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1
  let ρ := fun w : ℝ × (ℝ × ℝ) => (d w.1).rho w.2
  let η := fun w : ℝ × (ℝ × ℝ) => (d w.1).eta w.2.2
  let ac := fun w : ℝ × (ℝ × ℝ) => a w*PeriodicFisherDensity.entropyScalar d S (w.1,w.2.1)/2
  let J := fun w => σ w*(A w/2+ρ w*B w-F w)+
    r w*a w*PeriodicFisherDensity.entropyScalar d S (w.1,w.2.1)/2
  let K := fun w => η w*(B w/2-Z w)
  let fx := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => P (w.1,z)) w.2/P w
  let gy := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => P (w.1,z)) w.2/P w
  let W := p₂.weakRelativeCurrentWork p₁ M S mLog n
  let wt := fun w : ℝ × (ℝ × ℝ) => β w.1
  let Q := fun w => (A w)^2+2*ρ w*A w*B w+(B w)^2
  let U := fun w => A w*F w+B w*Z w
  let V := fun w => wt w*Fx w*J₁ w+wt w*Fy w*K₁ w
  let L := fun w => wt w*(r w*(H w*j₂ w+G w*k₂ w))
  let All := fun w => -(wt w*Q w)/2+wt w*U w+V w+L w
  have hp₀ : ∀ w ∈ R, P w ≠ 0 := fun w hw => (p₂.positive w.1 hw.1 w.2).ne'
  have ss : R ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have crho : ContinuousOn ρ R := hd.correlation.continuousOn.mono ss
  have ceta : ContinuousOn η R := hd.factor.continuousOn.comp
    (continuous_fst.prodMk continuous_snd.snd).continuousOn (fun w hw => ⟨hw.1,mem_univ _⟩)
  have cq : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => p₂.price (w.1,w.2.1)) R :=
    p₂.continuousOn_price_lift_jets hT.le hx hy.le hj 0
  have cqx : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => deriv (fun x => p₂.price (w.1,x)) w.2.1) R := by
    apply (p₂.continuousOn_price_lift_jets hT.le hx hy.le hj 1).congr
    intro w hw
    have hh := marginal_contDiff_two Ly _ (p₂.spatial_regular w.1 hw.1)
    exact (congrFun (partialX_price_lift _ (hh.differentiable (by norm_num))) w.2).symm
  have ca : ContinuousOn a R := hd.price.continuousOn.comp
    (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun w hw => ⟨hw.1,mem_univ _⟩)
  have cax : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => deriv (d w.1).a w.2.1) R := by
    have hh := continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1
    exact (hh.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).congr (fun w _ => fderiv_apply_one_eq_deriv.symm)

  have cac : ContinuousOn ac R :=
    (ca.mul (((cqx.div cq (fun w hw => (p₂.price_pos hy w.1 hw.1 w.2.1).ne')).add
      (cax.div ca (fun w _ => ((d w.1).pa w.2.1).ne'))).add continuousOn_const)).div_const 2
  have cfx : ContinuousOn fx R := hj.partialX.div p₂.continuous_density hp₀
  have cgy : ContinuousOn gy R := hj.partialY.div p₂.continuous_density hp₀
  have cj : ContinuousOn j₂ R :=
    (p₂.continuousOn_classical_price_current hT hx hy perX perY hd hj).1.div p₂.continuous_density hp₀
  have ck : ContinuousOn k₂ R :=
    (p₂.continuousOn_classical_factor_current hT hd hj).1.div p₂.continuous_density hp₀
  have cFx : ContinuousOn Fx R := p₂.continuousOn_conditionalLog_jets hT.le hx hy hj 1
  have cFy : ContinuousOn Fy R := p₂.continuousOn_conditionalLog_jets hT.le hx hy hj 2
  have b (f : ℝ × (ℝ × ℝ) → ℝ) (hf : ContinuousOn f R) : MemLp f ∞ μ :=
    memLp_top_of_continuousOn_cylinder hf
  have iJ : MemLp J 2 μ := by
    have hi := (b _ cac).fun_mul (r := 2) p₁.root_L2
    have hh := bσ.fun_mul (r := 2) ((iA.const_mul (1/2)).add ((b _ crho).fun_mul (r := 2) iB) |>.sub iF)
    convert hh.add hi using 1
    funext w
    simp only [J,ac,Pi.add_apply,Pi.sub_apply]
    ring
  have iK : MemLp K 2 μ := by
    have hh := (b _ ceta).fun_mul (r := 2) ((iB.const_mul (1/2)).sub iZ)
    convert hh using 1
    funext w
    simp only [K,Pi.sub_apply]
    ring
  have iH : MemLp H 2 μ := by
    have hh := (p₁.rootPrice_L2.const_mul 2).sub ((b _ cfx).fun_mul (r := 2) p₁.root_L2)
    convert hh using 1
    funext w
    simp only [H,fx,Pi.sub_apply]
    ring
  have iG : MemLp G 2 μ := by
    have hh := (p₁.rootFactor_L2.const_mul 2).sub ((b _ cgy).fun_mul (r := 2) p₁.root_L2)
    convert hh using 1
    funext w
    simp only [G,gy,Pi.sub_apply]
    ring
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hm' : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂μ, 0 < M (w.1,w.2.1) :=
    e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hm)
  have hcurr : ∀ᵐ w ∂μ, J₁ w=r w*J w ∧ K₁ w=r w*K w := by
    filter_upwards [hm',p₁.nonnegative] with w hmw hpw
    exact p₁.entropyFields_eq_currents d M S mLog n w hmw hpw
  have iJ₁ : Integrable J₁ μ :=
    (p₁.root_L2.integrable_mul iJ).congr (hcurr.mono (fun w hw => hw.1.symm))
  have iK₁ : Integrable K₁ μ :=
    (p₁.root_L2.integrable_mul iK).congr (hcurr.mono (fun w hw => hw.2.symm))
  have iW : Integrable W μ := by
    have hh := ((iJ.sub ((b _ cj).fun_mul (r := 2) p₁.root_L2)).integrable_mul iH).neg.sub
      ((iK.sub ((b _ ck).fun_mul (r := 2) p₁.root_L2)).integrable_mul iG)
    convert hh using 1
    funext w
    change -(J w-r w*j₂ w)*H w-(K w-r w*k₂ w)*G w = _
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  have cwt : ContinuousOn wt R := (cβ.comp continuous_fst).continuousOn
  have iWβ : Integrable (fun w => wt w*W w) μ := integrable_cylinder_continuousOn_mul cwt iW
  have iQ : Integrable Q μ := by
    have hh := ((iA.integrable_mul iA).add
      ((((b _ crho).fun_mul (r := 2) iA).integrable_mul iB).const_mul 2)).add (iB.integrable_mul iB)
    convert hh using 1
    funext w
    simp only [Q,Pi.add_apply,Pi.mul_apply]
    ring
  have iU : Integrable U μ := (iA.integrable_mul iF).add (iB.integrable_mul iZ)
  have iV : Integrable V μ :=
    (integrable_cylinder_continuousOn_mul (cwt.mul cFx) iJ₁).add
      (integrable_cylinder_continuousOn_mul (cwt.mul cFy) iK₁)
  have iL : Integrable L μ := by
    have hh := p₁.root_L2.integrable_mul (((b _ cj).fun_mul (r := 2) iH).add ((b _ ck).fun_mul (r := 2) iG))
    apply integrable_cylinder_continuousOn_mul cwt
    convert hh using 1
    funext w
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  have iQβ : Integrable (fun w => -(wt w*Q w)/2) μ :=
    (integrable_cylinder_continuousOn_mul cwt iQ).neg.div_const 2
  have iUβ : Integrable (fun w => wt w*U w) μ := integrable_cylinder_continuousOn_mul cwt iU
  have iR : Integrable All μ := ((iQβ.add iUβ).add iV).add iL
  have he : All =ᵐ[μ] fun w => wt w*W w+wt w*Corr w := by
    filter_upwards [hm',p₁.nonnegative,active_rect_ae_cylinder T Lx Ly] with w hmw hpw hw
    obtain ⟨hx',hy'⟩ := p₂.partial_conditionalLog hy w hw.1
    change Fx w=fx w-S (w.1,w.2.1) at hx'
    change Fy w=gy w at hy'
    have h := p₁.entropyFields_relative_pairing d M S mLog n w hmw hpw (fx w) (gy w) (j₂ w) (k₂ w)
    change -Q w/2+A w*F w+B w*Z w+J₁ w*(fx w-S (w.1,w.2.1))+K₁ w*gy w+
      r w*(H w*j₂ w+G w*k₂ w) =
        W w+(mLog (w.1,w.2.1)-n (w.1,w.2.1))*J₁ w+ac w*(r w*(A w/σ w)) at h
    change -(wt w*Q w)/2+wt w*U w+(wt w*Fx w*J₁ w+wt w*Fy w*K₁ w)+L w = _
    rw [hx',hy']
    unfold L U Corr ac at *
    linear_combination wt w*h
  have iCorr : Integrable (fun w => wt w*Corr w) μ := by
    refine (iR.sub iWβ).congr (he.mono ?_)
    intro w hw
    change All w-wt w*W w=wt w*Corr w
    rw [hw,add_sub_cancel_left]
  refine ⟨iWβ,?_⟩
  have hsplit : (∫ w, All w ∂μ) =
      (∫ w, -(wt w*Q w)/2 ∂μ)+(∫ w, wt w*U w ∂μ)+(∫ w, V w ∂μ)+(∫ w, L w ∂μ) := by
    unfold All
    exact (integral_add ((iQβ.add iUβ).add iV) iL).trans
      (congrArg (· + (∫ w, L w ∂μ)) ((integral_add (iQβ.add iUβ) iV).trans
        (congrArg (· + (∫ w, V w ∂μ)) (integral_add iQβ iUβ))))
  have hsplit' : (∫ w, All w ∂μ) =
      (∫ w, wt w*W w ∂μ)+(∫ w, wt w*Corr w ∂μ) :=
    (integral_congr_ae he).trans (integral_add iWβ iCorr)
  rw [integral_zero_of_ae_factor_integral_zero Corr β iCorr hc,add_zero] at hsplit'
  rw [integral_div,integral_neg] at hsplit
  exact hsplit.symm.trans hsplit'

end ClassicalCalibratedPeriodicSolution
end LSV
