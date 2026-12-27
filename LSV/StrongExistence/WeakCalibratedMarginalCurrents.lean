/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakCalibratedEntropyFields
import LSV.AEProductEquality
import LSV.WeakTorusCalibratedQuotient

/-! Marginal integration of the calibrated weak currents. This supplies
the cancellation of the scalar correction in the relative entropy test. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- The factor average of a price derivative is the weak derivative of
the price marginal, on the same spacetime cylinder. -/
theorem periodic_price_derivative_marginal {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (F D : ℝ × (ℝ × ℝ) → ℝ) (Q Qx : ℝ × ℝ → ℝ)
    (hF : HasPeriodicSpaceTimeWeakDerivative T Lx Ly F D (1,0))
    (hQ : (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, F (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure T Lx] Q)
    (hQx : AEMeasurable Qx (activePriceMeasure T Lx))
    (hw : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => Q (t,x)) (fun x => Qx (t,x))) :
    (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, D (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure T Lx] Qx := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hs := periodic_price_full_weak_fibres T Lx Ly hx hy F D hF
  apply ae_eq_prod_of_ae_fibres _ _ (e.integrable_comp_of_integrable hF.2.1).integral_prod_left.aemeasurable hQx
  filter_upwards [hF.1.prod_right_ae,hF.2.1.prod_right_ae,Measure.ae_ae_of_ae_prod hs,
    Measure.ae_ae_of_ae_prod hQ,hw] with t hp hd hs hQ hw
  exact periodic_raw_marginal_derivative Lx Ly hx _ _ _ _ hp hd hs hw hQ

/-- A periodic factor derivative has zero integral on almost every
time-price fibre. -/
theorem periodic_factor_derivative_marginal_zero {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (F D : ℝ × (ℝ × ℝ) → ℝ)
    (hF : HasPeriodicSpaceTimeWeakDerivative T Lx Ly F D (0,1)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx, (∫ y in Icc 0 Ly, D (tx.1,(tx.2,y)))=0 := by
  filter_upwards [periodic_factor_full_weak_fibres T Lx Ly hx hy F D hF] with tx ht
  simpa only [deriv_const,mul_zero,integral_zero,neg_zero,mul_one] using
    ht.2.2 (fun _ => 1) contDiff_const rfl

/-- A fibrewise cancellation survives a scalar time weight in the
distributional entropy balance. -/
theorem integral_zero_of_ae_factor_integral_zero {T Lx Ly : ℝ}
    (F : ℝ × (ℝ × ℝ) → ℝ) (β : ℝ → ℝ)
    (hi : Integrable (fun w => β w.1*F w) (activeRectMeasure T Lx Ly))
    (hF : ∀ᵐ tx ∂activePriceMeasure T Lx, (∫ y in Icc 0 Ly, F (tx.1,(tx.2,y)))=0) :
    (∫ w, β w.1*F w ∂activeRectMeasure T Lx Ly)=0 := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hi' := e.integrable_comp_of_integrable hi
  change (∫ w, β w.1*F w ∂(activeTimeMeasure T).prod
    ((volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly))))=0
  rw [← e.integral_comp' (fun w => β w.1*F w)]
  refine (integral_prod _ hi').trans ?_
  change (∫ tx : ℝ × ℝ, (∫ y in Icc 0 Ly, β tx.1*F (tx.1,(tx.2,y))) ∂activePriceMeasure T Lx)=0
  calc
    _ = ∫ _ : ℝ × ℝ, (0:ℝ) ∂activePriceMeasure T Lx :=
      integral_congr_ae (hF.mono (fun tx hz => by rw [integral_const_mul,hz,mul_zero]))
    _ = 0 := integral_zero _ _

namespace PeriodicFisherDensity

variable {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)

/-- The average price flux is (a q), because the flux divides by the
conditional moment of the same density. -/
theorem priceFlux_marginal (d : ℝ → PeriodicLSVCoefficients) (q : ℝ × ℝ → ℝ)
    (v : ℝ × (ℝ × ℝ) → ℝ) (hv : ∀ w, v w=(d w.1).V w.2)
    (hM : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < p.varianceMoment v q tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, p.priceFlux d (p.varianceMoment v q) (tx.1,(tx.2,y))) =
        (d tx.1).a tx.2*q tx := by
  filter_upwards [hM,hq] with tx hM hq
  have hn : p.varianceNumerator v tx ≠ 0 := by
    intro hn
    simp [varianceMoment,hn] at hM
  have he (y : ℝ) : p.priceFlux d (p.varianceMoment v q) (tx.1,(tx.2,y)) =
      (d tx.1).a tx.2*(v (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y)))/p.varianceMoment v q tx := by
    rw [priceFlux,hv]
    ring
  simp_rw [he,integral_div,integral_const_mul]
  change (d tx.1).a tx.2*p.varianceNumerator v tx/(p.varianceNumerator v tx/q tx) = _
  field_simp [hn,hq.ne']

/-- The scalar part of the price current is exactly (a c q/2).
The mixed flux drops out by periodicity. -/
theorem priceCurrent_marginal {v : ℝ × (ℝ × ℝ) → ℝ} (d : ℝ → PeriodicLSVCoefficients)
    (q qx mLog : ℝ × ℝ → ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (hv : ∀ w, v w=(d w.1).V w.2)
    (hM : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < p.varianceMoment v q tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx)
    (hD : AEMeasurable (fun tx : ℝ × ℝ =>
      deriv (d tx.1).a tx.2*q tx+(d tx.1).a tx.2*qx tx) (activePriceMeasure T Lx))
    (hAQ : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => (d t).a x*q (t,x)) (fun x => deriv (d t).a x*q (t,x)+(d t).a x*qx (t,x)))
    (hP : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d (p.varianceMoment v q))
      (p.priceFluxDerivative d (p.varianceMoment v q) mLog) (1,0))
    (hC : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d (p.varianceMoment v q))
      (p.mixedFluxDerivative d (p.varianceMoment v q)) (0,1)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, p.priceCurrent d (p.varianceMoment v q) mLog (tx.1,(tx.2,y))) =
        (d tx.1).a tx.2*entropyScalar d (fun w => qx w/q w) tx*q tx/2 := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  let M := p.varianceMoment v q
  have hP₀ := p.priceFlux_marginal d q v hv hM hq
  have hP₁ := periodic_price_derivative_marginal hx hy _ _ _ _ hP hP₀ hD hAQ
  have hC₀ := periodic_factor_derivative_marginal_zero hx hy _ _ hC
  filter_upwards [hq,hP₀,hP₁,hC₀,
    (e.integrable_comp_of_integrable hP.1).prod_right_ae,
    (e.integrable_comp_of_integrable hP.2.1).prod_right_ae,
    (e.integrable_comp_of_integrable hC.2.1).prod_right_ae]
    with tx hq hP₀ hP₁ hC₀ iP iX iY
  let P := fun y => p.priceFlux d M (tx.1,(tx.2,y))
  let X := fun y => p.priceFluxDerivative d M mLog (tx.1,(tx.2,y))
  let Y := fun y => p.mixedFluxDerivative d M (tx.1,(tx.2,y))
  change (∫ y in Icc 0 Ly, (X y+P y)/2+Y y) = _
  have iP : Integrable P (volume.restrict (Icc 0 Ly)) := iP
  have iX : Integrable X (volume.restrict (Icc 0 Ly)) := iX
  have iY : Integrable Y (volume.restrict (Icc 0 Ly)) := iY
  have hadd : (∫ y in Icc 0 Ly, X y+P y) =
      (∫ y in Icc 0 Ly, X y)+(∫ y in Icc 0 Ly, P y) := integral_add iX iP
  have hsplit : (∫ y in Icc 0 Ly, (X y+P y)/2+Y y) =
      (∫ y in Icc 0 Ly, (X y+P y)/2)+(∫ y in Icc 0 Ly, Y y) :=
    integral_add ((iX.add iP).div_const 2) iY
  rw [hsplit,integral_div,hadd]
  change (∫ y in Icc 0 Ly, P y) = _ at hP₀
  change (∫ y in Icc 0 Ly, X y) = _ at hP₁
  change (∫ y in Icc 0 Ly, Y y) = _ at hC₀
  rw [hP₀,hP₁,hC₀]
  unfold entropyScalar
  field_simp [hq.ne',((d tx.1).pa tx.2).ne']
  <;> ring

/-- The factor average of the weighted centered score contains precisely
the opposite scalar correction. No score is divided by the density. -/
theorem entropyPriceField_marginal (d : ℝ → PeriodicLSVCoefficients)
    (M q qx mLog n : ℝ × ℝ → ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (hM : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx)
    (hQ : (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, p.density (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure T Lx] q)
    (cQx : AEMeasurable qx (activePriceMeasure T Lx))
    (hQx : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => q (t,x)) (fun x => qx (t,x))) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let G := fun y => p.root (W y)*
         (p.entropyPriceField d M (fun w => qx w/q w) mLog n (W y)/entropyVolatility d M (W y))
       Integrable G (volume.restrict (Icc 0 Ly)) ∧ (∫ y in Icc 0 Ly, G y) = -(mLog tx-n tx)*q tx) := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hd := (p.density_gradients hx hy).1
  have hD := periodic_price_derivative_marginal hx hy _ _ _ _ hd hQ cQx hQx
  have hn := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p.nonnegative)
  filter_upwards [hM,hq,hQ,hD,hn,(e.integrable_comp_of_integrable hd.1).prod_right_ae,
    (e.integrable_comp_of_integrable hd.2.1).prod_right_ae] with tx hM hq hQ hD hn ip iD
  intro W G
  let P := fun y => p.density (W y)
  let D := fun y => p.priceDerivative (W y)
  let c := qx tx/q tx+(mLog tx-n tx)
  have ip : Integrable P (volume.restrict (Icc 0 Ly)) := ip
  have iD : Integrable D (volume.restrict (Icc 0 Ly)) := iD
  have he : G =ᵐ[volume.restrict (Icc 0 Ly)] (fun y => D y-c*P y) := by
    refine hn.mono ?_
    intro y hp
    have hσ : entropyVolatility d M (W y) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos ((d tx.1).pa tx.2) (div_pos ((d tx.1).pV (tx.2,y)) hM))).ne'
    have hsq : (p.root (W y))^2=P y := Real.sq_sqrt hp
    have hA : p.entropyPriceField d M (fun w => qx w/q w) mLog n (W y) =
        entropyVolatility d M (W y)*(2*p.rootPriceDerivative (W y)-c*p.root (W y)) := rfl
    change p.root (W y)*(p.entropyPriceField d M (fun w => qx w/q w) mLog n (W y)/
      entropyVolatility d M (W y))=D y-c*P y
    rw [hA,mul_div_cancel_left₀ _ hσ]
    unfold D priceDerivative
    linear_combination -c*hsq
  refine ⟨(iD.sub (ip.const_mul c)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub iD (ip.const_mul c),integral_const_mul]
  change (∫ y in Icc 0 Ly, P y)=_ at hQ
  change (∫ y in Icc 0 Ly, D y)=_ at hD
  rw [hQ,hD]
  unfold c
  field_simp [hq.ne']
  <;> ring

/-- The extra scalar terms from the weak entropy test and the logarithmic
classical comparison cancel on every fibre outside one null set. -/
theorem entropyScalarCorrection_zero {v : ℝ × (ℝ × ℝ) → ℝ} (d : ℝ → PeriodicLSVCoefficients)
    (q qx mLog n : ℝ × ℝ → ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (hv : ∀ w, v w=(d w.1).V w.2)
    (hM : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < p.varianceMoment v q tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx)
    (hQ : (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, p.density (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure T Lx] q)
    (cQx : AEMeasurable qx (activePriceMeasure T Lx))
    (hQx : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => q (t,x)) (fun x => qx (t,x)))
    (hD : AEMeasurable (fun tx : ℝ × ℝ =>
      deriv (d tx.1).a tx.2*q tx+(d tx.1).a tx.2*qx tx) (activePriceMeasure T Lx))
    (hAQ : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => (d t).a x*q (t,x)) (fun x => deriv (d t).a x*q (t,x)+(d t).a x*qx (t,x)))
    (hP : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d (p.varianceMoment v q))
      (p.priceFluxDerivative d (p.varianceMoment v q) mLog) (1,0))
    (hC : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d (p.varianceMoment v q))
      (p.mixedFluxDerivative d (p.varianceMoment v q)) (0,1)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (let W := fun y : ℝ => (tx.1,(tx.2,y))
       let M := p.varianceMoment v q
       let S := fun w => qx w/q w
       let c := entropyScalar d S tx
       let G := fun y => p.root (W y)*
         (p.entropyPriceField d M S mLog n (W y)/entropyVolatility d M (W y))
       (∫ y in Icc 0 Ly, (mLog tx-n tx)*p.priceCurrent d M mLog (W y)+(d tx.1).a tx.2*c/2*G y)=0) := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hi : Integrable (p.priceCurrent d (p.varianceMoment v q) mLog) (activeRectMeasure T Lx Ly) := by
    exact (((hP.2.1.add hP.1).div_const 2).add hC.2.1)
  filter_upwards [p.priceCurrent_marginal d q qx mLog hx hy hv hM hq hD hAQ hP hC,
    p.entropyPriceField_marginal d (p.varianceMoment v q) q qx mLog n hx hy hM hq hQ cQx hQx,
    (e.integrable_comp_of_integrable hi).prod_right_ae] with tx hJ hA iJ
  intro W M S c G
  have iJ : Integrable (fun y => p.priceCurrent d M mLog (W y)) (volume.restrict (Icc 0 Ly)) := iJ
  rw [integral_add (iJ.const_mul _) (hA.1.const_mul _),integral_const_mul,
    integral_const_mul,hJ,hA.2]
  ring

end PeriodicFisherDensity
end LSV
