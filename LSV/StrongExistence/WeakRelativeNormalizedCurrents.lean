/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeInitialBalance
import LSV.StrongExistence.ClassicalRelativeCurrentIdentity

/-! The two original normalizers in the relative current work. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The weak relative price score represented by zero on the zero set
of the weak density. Its weighted representative is the Fisher field. -/
def weakRelativePriceScore (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (2*p₁.rootPriceDerivative w-
    p₁.root w*(partialX (fun z => p₂.density (w.1,z)) w.2/p₂.density w))/p₁.root w

def weakRelativeFactorScore (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (2*p₁.rootFactorDerivative w-
    p₁.root w*(partialY (fun z => p₂.density (w.1,z)) w.2/p₂.density w))/p₁.root w

/-- The current work expanded into the raw relative scores and the two
conditional moments, before centering in the factor variable. The formula
also holds on the zero set, using the weak Sobolev gradients of the root. -/
theorem weakRelativeCurrentWork_normalized (M S mLog n : ℝ × ℝ → ℝ)
    (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 T)
    (perX : (d w.1).Lx=Lx) (perY : (d w.1).Ly=Ly)
    (hm : 0 < M (w.1,w.2.1)) (hp : 0 ≤ p₁.density w)
    (hz : p₁.density w=0 → p₁.rootPriceDerivative w=0 ∧ p₁.rootFactorDerivative w=0) :
    let D := d w.1
    let P := fun z => p₂.density (w.1,z)
    let M₂ := classicalConditionalMoment D.Ly P D.V
    let m₂ := deriv (fun x => Real.log (M₂ x)) w.2.1
    let L₂ := partialX P w.2/P w.2-m₂+deriv D.a w.2.1/D.a w.2.1+partialX D.V w.2/D.V w.2+1
    let J₂ := partialY D.classicalMixedKernel w.2+D.classicalMixedKernel w.2*(partialY P w.2/P w.2)
    let A₁ := D.a w.2.1*D.V w.2/M (w.1,w.2.1)
    let C₁ := D.classicalMixedKernel w.2/Real.sqrt (M (w.1,w.2.1))
    let δ := 1-M (w.1,w.2.1)/M₂ w.2.1
    let δr := (Real.sqrt (M (w.1,w.2.1)))⁻¹-(Real.sqrt (M₂ w.2.1))⁻¹
    let h := p₂.weakRelativePriceScore p₁ w
    let g := p₂.weakRelativeFactorScore p₁ w
    p₂.weakRelativeCurrentWork p₁ M S mLog n w =
      p₁.density w*(-(A₁*(h-(mLog (w.1,w.2.1)-m₂))/2+A₁*δ*L₂/2+C₁*g+δr*J₂)*h-
        (D.eta w.2.2)^2*g^2/2) := by
  intro D P M₂ m₂ L₂ J₂ A₁ C₁ δ δr h g
  let tx := (w.1,w.2.1)
  let r := p₁.root w
  let f₂ := partialX P w.2/P w.2
  let g₂ := partialY P w.2/P w.2
  let H := 2*p₁.rootPriceDerivative w-r*f₂
  let G := 2*p₁.rootFactorDerivative w-r*g₂
  let j₂ := D.classicalXCurrent P w.2/P w.2
  let k₂ := D.classicalYCurrent P w.2/P w.2
  let u := p₁.density w
  have hh := sqrt_weighted_relative_score (G := p₁.rootPriceDerivative w) (f := f₂) hp (fun h => (hz h).1)
  have hg := sqrt_weighted_relative_score (G := p₁.rootFactorDerivative w) (f := g₂) hp (fun h => (hz h).2)
  change r*h=H ∧ u*h=p₁.priceDerivative w-u*f₂ ∧ u*h^2=H^2 at hh
  change r*g=G ∧ u*g=p₁.factorDerivative w-u*g₂ ∧ u*g^2=G^2 at hg
  have hxw : p₁.priceDerivative w=u*(h+f₂) := by linear_combination -hh.2.1
  have hyw : p₁.factorDerivative w=u*(g+g₂) := by linear_combination -hg.2.1
  have hr : r^2=u := Real.sq_sqrt hp
  have cp := p₂.spatial_regular w.1 ht
  have pP := p₂.positive w.1 ht
  have pP0 : P w.2 ≠ 0 := (pP w.2).ne'
  have pp : PeriodicXY P D.Lx D.Ly := by
    change PeriodicXY P (d w.1).Lx (d w.1).Ly
    rw [perX,perY]
    exact p₂.periodic w.1 ht
  have hM₂ : 0 < M₂ w.2.1 := (classicalConditionalMoment_regular D.Lx D.Ly D.hLy P D.V cp
    (D.sV.of_le (by simp)) pP D.pV pp D.per_V).2.2 w.2.1
  have hj₂ : j₂ = (D.a w.2.1*D.V w.2/M₂ w.2.1)*L₂/2+J₂/Real.sqrt (M₂ w.2.1) := by
    unfold j₂ PeriodicLSVCoefficients.classicalXCurrent
    rw [D.classical_normalized_price_current P cp pP pp,
      D.classical_normalized_mixed_current P cp pP pp]
    change (P w.2*(D.a w.2.1*D.V w.2/M₂ w.2.1)*L₂/2+P w.2*J₂/Real.sqrt (M₂ w.2.1))/P w.2 = _
    field_simp [pP0]
  have hk₂ : k₂ = (D.eta w.2.2)^2*g₂/2+D.eta w.2.2*deriv D.eta w.2.2-D.b w.2.2 := by
    unfold k₂
    rw [D.classical_normalized_factor_current P cp pP]
    change P w.2*((D.eta w.2.2)^2*g₂/2+D.eta w.2.2*deriv D.eta w.2.2-D.b w.2.2)/P w.2=_
    field_simp [pP0]
  have hj₁ : p₁.priceCurrent d M mLog w-u*j₂ =
      u*(A₁*(h-(mLog tx-m₂))/2+A₁*δ*L₂/2+C₁*g+δr*J₂) := by
    rw [hj₂]
    unfold PeriodicFisherDensity.priceCurrent PeriodicFisherDensity.priceFluxDerivative
      PeriodicFisherDensity.priceFlux PeriodicFisherDensity.mixedFluxDerivative
    dsimp only
    rw [D.partialX_priceKernel w.2,hxw,hyw]
    unfold A₁ C₁ L₂ J₂ δ δr D tx u f₂ g₂
    field_simp [hm.ne',hM₂.ne',pP0,(D.pa w.2.1).ne',(D.pV w.2).ne',
      (Real.sqrt_pos.mpr hm).ne',(Real.sqrt_pos.mpr hM₂).ne']
    ring
  have hk₁ : p₁.factorCurrent d w-u*k₂ = u*((D.eta w.2.2)^2*g/2) := by
    rw [hk₂]
    unfold PeriodicFisherDensity.factorCurrent PeriodicFisherDensity.factorFluxDerivative
      PeriodicFisherDensity.driftFlux
    dsimp only
    rw [D.partialY_factorKernel w.2,hyw]
    ring
  let σ := PeriodicFisherDensity.entropyVolatility d M w
  let A := p₁.entropyPriceField d M S mLog n w
  let B := p₁.entropyFactorField d w
  let F := p₁.entropyPriceSource d M S n w
  let Z := p₁.entropyFactorSource d w
  let c := PeriodicFisherDensity.entropyScalar d S tx
  let J := σ*(A/2+D.rho w.2*B-F)+r*D.a w.2.1*c/2
  let K := D.eta w.2.2*(B/2-Z)
  obtain ⟨hJ,hK⟩ := p₁.entropyFields_eq_currents d M S mLog n w hm hp
  change p₁.priceCurrent d M mLog w=r*J at hJ
  change p₁.factorCurrent d w=r*K at hK
  change -(J-r*j₂)*H-(K-r*k₂)*G = _
  rw [← hh.1,← hg.1]
  calc
    _ = -(p₁.priceCurrent d M mLog w-u*j₂)*h-(p₁.factorCurrent d w-u*k₂)*g := by
      rw [hJ,hK,← hr]
      ring
    _ = _ := by
      rw [hj₁,hk₁]
      change -(u*(A₁*(h-(mLog tx-m₂))/2+A₁*δ*L₂/2+C₁*g+δr*J₂))*h-
        (u*((D.eta w.2.2)^2*g/2))*g = _
      ring

/-- Identity (15.29) for the actual weak density. The logarithmic
derivative of each moment uses its own tilted conditional density. -/
theorem weak_relative_log_moment_derivative (hx : 0 < Lx) (hy : 0 < Ly)
    (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => q (tx.1,x)) tx.2
    let M := p₁.varianceMoment V q
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) →
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let D := d tx.1
       let P := fun z => p₂.density (tx.1,z)
       let k₁ := fun y => V (W y)*p₁.density (W y)/p₁.varianceNumerator V tx
       let k₂ := fun y => D.V (tx.2,y)*P (tx.2,y)/marginal Ly (fun z => D.V z*P z) tx.2
       let h := fun y => p₂.weakRelativePriceScore p₁ (W y)
       let ℓ := fun y => partialX P (tx.2,y)/P (tx.2,y)+Vx (W y)/V (W y)
       Integrable (fun y => k₁ y*h y) (volume.restrict (Icc 0 Ly)) ∧
       Integrable (fun y => (k₁ y-k₂ y)*ℓ y) (volume.restrict (Icc 0 Ly)) ∧
       p₁.varianceMomentLogDerivative V Vx q qx tx-
         deriv (fun x => Real.log (classicalConditionalMoment D.Ly P D.V x)) tx.2 =
        (∫ y in Icc 0 Ly, k₁ y*h y)+(∫ y in Icc 0 Ly, (k₁ y-k₂ y)*ℓ y)) := by
  intro V Vx q qx M hM
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  obtain ⟨hgrad,_,hzero⟩ := p₁.density_gradients hx hy
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hp := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p₁.nonnegative)
  have hz := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hzero)
  filter_upwards [hM,ht,hp,hz,(e.integrable_comp_of_integrable hgrad.1).prod_right_ae,
    (e.integrable_comp_of_integrable hgrad.2.1).prod_right_ae] with tx hm ht hp hz ip ig
  intro W D P k₁ k₂ h ℓ
  let N := p₁.varianceNumerator V tx
  let f₂ := fun y => partialX P (tx.2,y)/P (tx.2,y)
  let f₁ := fun y => p₁.density (W y)
  let G := fun y => p₁.priceDerivative (W y)
  let v := fun y => V (W y)
  let vx := fun y => Vx (W y)
  have ip : Integrable f₁ ν := ip
  have ig : Integrable G ν := ig
  have hq : 0 < q tx := p₂.price_pos hy tx.1 ht tx.2
  have hN : 0 < N := by
    have hh : M tx*q tx=N := div_mul_cancel₀ _ hq.ne'
    rw [← hh]
    exact mul_pos hm hq
  have cp := (p₂.spatial_regular tx.1 ht).of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have hp₂ := p₂.positive tx.1 ht
  have cs : Continuous (fun y : ℝ => (tx.2,y)) := continuous_const.prodMk continuous_id
  have cf₂ : Continuous f₂ :=
    ((continuous_partialX_of_contDiff_one P cp).comp cs).div (cp.continuous.comp cs)
      (fun y => (hp₂ (tx.2,y)).ne')
  have cv : Continuous v := D.sV.continuous.comp cs
  have cvx : Continuous vx := (smooth_partialX _ D.sV).continuous.comp cs
  have cℓ : Continuous ℓ := cf₂.add (cvx.div cv (fun y => (D.pV (tx.2,y)).ne'))
  have ck₂ : Continuous k₂ := (cv.mul (cp.continuous.comp cs)).div_const _
  have im (C f : ℝ → ℝ) (cC : Continuous C) (iF : Integrable f ν) :
      Integrable (fun y => C y*f y) ν := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cC.continuousOn
    exact iF.bdd_mul cC.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hB)
  have hs : ∀ᵐ y ∂ν, f₁ y*h y=G y-f₁ y*f₂ y := by
    filter_upwards [hp,hz] with y hp hz
    exact (sqrt_weighted_relative_score (G := p₁.rootPriceDerivative (W y)) (f := f₂ y)
      hp (fun h => (hz h).1)).2.1
  have ik₁ : Integrable k₁ ν := by
    refine (im _ f₁ (cv.div_const N) ip).congr (ae_of_all _ ?_)
    intro y
    change v y/N*f₁ y=v y*f₁ y/N
    ring
  have ih : Integrable (fun y => k₁ y*h y) ν := by
    refine (im _ _ (cv.div_const N) (ig.sub (im f₂ f₁ cf₂ ip))).congr (hs.mono ?_)
    intro y hy'
    change (v y/N)*(G y-f₂ y*f₁ y)=v y*f₁ y/N*h y
    linear_combination -(v y/N)*hy'
  have ik₁ℓ : Integrable (fun y => k₁ y*ℓ y) ν := by
    have hi := im ℓ k₁ cℓ ik₁
    exact hi.congr (ae_of_all _ (fun y => mul_comm _ _))
  have ik₂ℓ : Integrable (fun y => k₂ y*ℓ y) ν := (ck₂.mul cℓ).integrableOn_Icc
  have ie : Integrable (fun y => (k₁ y-k₂ y)*ℓ y) ν := by
    exact (ik₁ℓ.sub ik₂ℓ).congr (ae_of_all _ (fun y => (sub_mul (k₁ y) (k₂ y) (ℓ y)).symm))
  refine ⟨ih,ie,?_⟩
  have hm₁ : p₁.varianceMomentLogDerivative V Vx q qx tx =
      (∫ y in Icc 0 Ly, k₁ y*h y)+(∫ y in Icc 0 Ly, k₁ y*ℓ y)-qx tx/q tx := by
    have heq : p₁.varianceMomentLogDerivative V Vx q qx tx =
        p₁.varianceNumeratorDerivative V Vx tx/N-qx tx/q tx := by
      unfold PeriodicFisherDensity.varianceMomentLogDerivative PeriodicFisherDensity.varianceMomentDerivative
      change ((p₁.varianceNumeratorDerivative V Vx tx/q tx)-(N/q tx)*(qx tx/q tx))/(N/q tx)=_
      field_simp [hq.ne',hN.ne']
    rw [heq,sub_left_inj]
    change (∫ y in Icc 0 Ly, v y*G y+vx y*f₁ y)/N=_
    rw [← integral_div,← integral_add ih ik₁ℓ]
    apply integral_congr_ae
    refine hs.mono ?_
    intro y h
    change (v y*G y+vx y*f₁ y)/N=v y*f₁ y/N*p₂.weakRelativePriceScore p₁ (W y)+
      v y*f₁ y/N*(f₂ y+vx y/v y)
    have hv : v y ≠ 0 := (D.pV (tx.2,y)).ne'
    field_simp [hN.ne',hv]
    linear_combination -(v y)*h
  have hm₂ := classical_log_moment_as_tilt_mean Ly hy P D.V cp (D.sV.of_le (by simp))
    hp₂ D.pV tx.2
  have hqx : marginal Ly (partialX P) tx.2=qx tx :=
    (marginal_derivative_of_contDiff_one Ly P cp tx.2).deriv.symm
  have he : (∫ y in Icc 0 Ly, (k₁ y-k₂ y)*ℓ y) =
      (∫ y in Icc 0 Ly, k₁ y*ℓ y)-(∫ y in Icc 0 Ly, k₂ y*ℓ y) := by
    simp_rw [sub_mul]
    exact integral_sub ik₁ℓ ik₂ℓ
  change deriv (fun x => Real.log (classicalConditionalMoment Ly P D.V x)) tx.2 =
    (∫ y in Icc 0 Ly, k₂ y*ℓ y)-marginal Ly (partialX P) tx.2/q tx at hm₂
  change p₁.varianceMomentLogDerivative V Vx q qx tx-
    deriv (fun x => Real.log (classicalConditionalMoment (d tx.1).Ly P D.V x)) tx.2 = _
  rw [perY tx.1 ht,hm₁,hm₂,hqx,he]
  ring

end LSV.ClassicalCalibratedPeriodicSolution
