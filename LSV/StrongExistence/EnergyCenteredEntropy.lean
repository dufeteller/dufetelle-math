/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyFisherDensity
import LSV.ScalarCompactTestTimeControl
import LSV.StrongExistence.EnergyCalibratedDrift
import LSV.StrongExistence.WeakCalibratedMarginalCurrents
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! The centred entropy work of (15.35), interpreted on the Fisher
representative of a weak energy density. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV

/-- The Fisher representative constructed from an energy density recovers
the two original weak derivatives, including on the zero set. -/
theorem CalibratedDensityFields.toFisherDensity_derivatives {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (hx : 0 < Lx) (hy : 0 < Ly)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hn : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (hX : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hY : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (hFx : Integrable (fun w => p.priceDerivative w^2/p.density w) (activeRectMeasure T Lx Ly))
    (hFy : Integrable (fun w => p.factorDerivative w^2/p.density w) (activeRectMeasure T Lx Ly)) :
    let F := p.toFisherDensity hx hy hp hn hX hY hFx hFy
    ∀ᵐ w ∂activeRectMeasure T Lx Ly, F.priceDerivative w = p.priceDerivative w ∧
      F.factorDerivative w = p.factorDerivative w ∧
      (p.density w=0 → F.rootPriceDerivative w=0 ∧ F.rootFactorDerivative w=0) := by
  intro F
  filter_upwards [hn, periodic_price_weak_derivative_zero_set hx hy p.density p.priceDerivative hX hn,
    periodic_factor_weak_derivative_zero_set hx hy p.density p.factorDerivative hY hn] with w hw hx₀ hy₀
  change 0 ≤ p.density w at hw
  change (p.density w = 0 → p.priceDerivative w = 0) at hx₀
  change (p.density w = 0 → p.factorDerivative w = 0) at hy₀
  have H (g : ℝ) (hz : p.density w=0 → g=0) :
      2*Real.sqrt (p.density w)*rootGradient (1/2) (p.density w) g=g := by
    rcases hw.eq_or_lt with h | h
    · simp [← h,hz h.symm]
    · unfold rootGradient
      rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.rpow_neg h.le,← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr h).ne']
  refine ⟨H _ hx₀,H _ hy₀,?_⟩
  intro hz
  change rootGradient (1/2) (p.density w) (p.priceDerivative w) = 0 ∧
    rootGradient (1/2) (p.density w) (p.factorDerivative w) = 0
  simp [rootGradient,hx₀ hz,hy₀ hz]

namespace PeriodicFisherDensity

variable {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)

/-- The centred joint work consists of the logarithmic work of the
original currents, the scalar logarithmic-score term, and the same
two fibre corrections as in the weak–strong comparison. -/
theorem centered_entropy_work_eq_current (d : ℝ → PeriodicLSVCoefficients)
    (M S mLog n : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ))
    (hm : 0 < M (w.1,w.2.1)) (hp : 0 ≤ p.density w)
    (hz : p.density w=0 → p.rootPriceDerivative w=0 ∧ p.rootFactorDerivative w=0) :
    let tx := (w.1,w.2.1)
    let σ := entropyVolatility d M w
    let A := p.entropyPriceField d M S mLog n w
    let B := p.entropyFactorField d w
    let F := p.entropyPriceSource d M S n w
    let Z := p.entropyFactorSource d w
    let J := p.priceCurrent d M mLog w
    let K := p.factorCurrent d w
    (-(A^2+2*(d w.1).rho w.2*A*B+B^2)/2+A*F+B*Z =
      -(p.priceDerivative w*J+p.factorDerivative w*K)/p.density w + S tx*J +
      ((mLog tx-n tx)*J+(d w.1).a w.2.1*entropyScalar d S tx/2*(p.root w*(A/σ)))) := by
  intro tx σ A B F Z J K
  let r := p.root w
  let j := σ*(A/2+(d w.1).rho w.2*B-F)+r*(d w.1).a w.2.1*entropyScalar d S tx/2
  let k := (d w.1).eta w.2.2*(B/2-Z)
  obtain ⟨hJ,hK⟩ := p.entropyFields_eq_currents d M S mLog n w hm hp
  change J=r*j at hJ
  change K=r*k at hK
  have h := p.entropyFields_relative_pairing d M S mLog n w hm hp (S tx) 0 0 0
  simp only [tx,sub_self,mul_zero,add_zero,sub_zero] at h
  change _ = -j*(2*p.rootPriceDerivative w-r*S tx)-k*(2*p.rootFactorDerivative w)+
    (mLog tx-n tx)*J+(d w.1).a w.2.1*entropyScalar d S tx/2*(r*(A/σ)) at h
  change -(A^2+2*(d w.1).rho w.2*A*B+B^2)/2+A*F+B*Z = _ at h
  have work : (p.priceDerivative w*J+p.factorDerivative w*K)/p.density w =
      2*p.rootPriceDerivative w*j+2*p.rootFactorDerivative w*k := by
    rcases hp.eq_or_lt with h0 | hp
    · obtain ⟨hx,hy⟩ := hz h0.symm
      simp [← h0,hx,hy]
    · have hsq : r^2=p.density w := Real.sq_sqrt hp.le
      rw [hJ,hK]
      change (2*r*p.rootPriceDerivative w*(r*j)+2*r*p.rootFactorDerivative w*(r*k))/p.density w = _
      field_simp [hp.ne']
      rw [← hsq]
      ring
  rw [h,neg_div,work,hJ]
  ring

set_option maxHeartbeats 650000 in
/-- Integration in the factor variable removes both centred corrections
and leaves the scalar price current paired against the scalar score. -/
theorem centered_entropy_work_slices (d : ℝ → PeriodicLSVCoefficients)
    (q qx mLog n : ℝ × ℝ → ℝ) (hx : 0 < Lx) (hy : 0 < Ly) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let M := p.varianceMoment V q
    let S := fun tx => qx tx/q tx
    let c := entropyScalar d S
    let σ := entropyVolatility d M
    let A := p.entropyPriceField d M S mLog n
    let B := p.entropyFactorField d
    let F := p.entropyPriceSource d M S n
    let Z := p.entropyFactorSource d
    let J := p.priceCurrent d M mLog
    let K := p.factorCurrent d
    let axq := fun tx : ℝ × ℝ => deriv (d tx.1).a tx.2*q tx+(d tx.1).a tx.2*qx tx
    let Q := fun w => (A w)^2+2*(d w.1).rho w.2*A w*B w+(B w)^2
    let U := fun w => A w*F w+B w*Z w
    let W := fun w => -(p.priceDerivative w*J w+p.factorDerivative w*K w)/p.density w
    let μ := activeRectMeasure T Lx Ly
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) →
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx) →
    (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly, p.density (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure T Lx] q →
    AEMeasurable qx (activePriceMeasure T Lx) → AEMeasurable axq (activePriceMeasure T Lx) →
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => q (t,x)) (fun x => qx (t,x))) →
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => (d t).a x*q (t,x)) (fun x => axq (t,x))) →
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.priceFlux d M) (p.priceFluxDerivative d M mLog) (1,0) →
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p.mixedFlux d M) (p.mixedFluxDerivative d M) (0,1) →
    MemLp (fun w : ℝ × (ℝ × ℝ) => (d w.1).rho w.2) ∞ μ →
    MemLp S ∞ (activePriceMeasure T Lx) →
    MemLp (fun tx => (d tx.1).a tx.2*c tx/2) ∞ (activePriceMeasure T Lx) →
    MemLp (fun w => (σ w)⁻¹) ∞ μ →
    MemLp (mLog-n) 2 (activePriceMeasure T Lx) → MemLp J 2 μ →
    MemLp A 2 μ → MemLp B 2 μ → MemLp F 2 μ → MemLp Z 2 μ →
    Integrable Q μ ∧ Integrable U μ ∧ Integrable W μ ∧
    ∀ᵐ t ∂activeTimeMeasure T,
      (∫ z, -(Q (t,z))/2+U (t,z) ∂rectangleMeasure Lx Ly) =
        (∫ z, W (t,z) ∂rectangleMeasure Lx Ly)+
        (∫ x in Icc 0 Lx, S (t,x)*((d t).a x*c (t,x)*q (t,x)/2)) := by
  intro V M S c σ A B F Z J K axq Q U W μ
    hM hq hQ cQx cAQ hQx hAQ hP hC bρ bS bac bσim hm iJ iA iB iF iZ
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let ac := fun tx : ℝ × ℝ => (d tx.1).a tx.2*c tx/2
  let G := fun w : ℝ × (ℝ × ℝ) => p.root w*(A w/σ w)
  let C := fun w : ℝ × (ℝ × ℝ) => (mLog (w.1,w.2.1)-n (w.1,w.2.1))*J w+ac (w.1,w.2.1)*G w
  let I := fun w : ℝ × (ℝ × ℝ) => S (w.1,w.2.1)*J w
  let R := fun w => -Q w/2+U w
  have liftTop (f : ℝ × ℝ → ℝ) (hf : MemLp f ∞ (activePriceMeasure T Lx)) :
      MemLp (fun w : ℝ × (ℝ × ℝ) => f (w.1,w.2.1)) ∞ μ :=
    (hf.comp_fst ν).comp_measurePreserving e.symm
  have iQ : Integrable Q μ := by
    have hh := ((iA.integrable_mul iA).add
      (((bρ.fun_mul (r := 2) iA).integrable_mul iB).const_mul 2)).add (iB.integrable_mul iB)
    refine hh.congr (ae_of_all _ fun w => ?_)
    simp only [Pi.add_apply,Pi.mul_apply,Q]
    ring
  have iU : Integrable U μ := (iA.integrable_mul iF).add (iB.integrable_mul iZ)
  have iR : Integrable R μ := (iQ.neg.div_const 2).add iU
  have iG : Integrable G μ :=
    p.root_L2.integrable_mul (by simpa only [div_eq_mul_inv,mul_comm (A _)] using bσim.fun_mul (r := 2) iA)
  have iC : Integrable C μ :=
    (((hm.comp_fst ν).comp_measurePreserving e.symm).integrable_mul iJ).add
      ((liftTop ac bac).integrable_mul (memLp_one_iff_integrable.2 iG))
  have iI : Integrable I μ := ((liftTop S bS).fun_mul (r := 2) iJ).integrable (by norm_num)
  have eq : ∀ᵐ w ∂μ, R w=W w+I w+C w := by
    filter_upwards [e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hM),
      p.nonnegative,(p.density_gradients hx hy).2.2] with w hw hp hzero
    simpa only [R,U,Q,W,I,C,ac,G,J,K,A,B,F,Z,c,σ,add_assoc] using p.centered_entropy_work_eq_current d M S mLog n w hw hp hzero
  have iW : Integrable W μ := by
    apply ((iR.sub iI).sub iC).congr
    filter_upwards [eq] with w hw
    change R w-I w-C w=W w
    rw [hw]
    ring
  have hC₀ := p.entropyScalarCorrection_zero d q qx mLog n hx hy (fun _ => rfl)
    hM hq hQ cQx hQx cAQ hAQ hP hC
  have hJ := p.priceCurrent_marginal d q qx mLog hx hy (fun _ => rfl) hM hq cAQ hAQ hP hC
  refine ⟨iQ,iU,iW,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod eq,iW.prod_right_ae,iI.prod_right_ae,iC.prod_right_ae,
    Measure.ae_ae_of_ae_prod hC₀, Measure.ae_ae_of_ae_prod hJ] with t ht w i c₀ eC eJ
  change (∫ z, R (t,z) ∂rectangleMeasure Lx Ly) = _
  have K₀ : (∫ z, C (t,z) ∂rectangleMeasure Lx Ly)=0 := by
    rw [rectangleMeasure,integral_prod _ c₀]
    exact (integral_congr_ae eC).trans (integral_zero _ _)
  have KI : (∫ z, I (t,z) ∂rectangleMeasure Lx Ly) =
      ∫ x in Icc 0 Lx, S (t,x)*((d t).a x*c (t,x)*q (t,x)/2) := by
    rw [rectangleMeasure,integral_prod _ i]
    apply integral_congr_ae
    filter_upwards [eJ] with x hx
    change (∫ y in Icc 0 Ly, S (t,x)*J (t,(x,y))) = _
    rw [integral_const_mul, hx]
  calc
    _ = ∫ z, W (t,z)+I (t,z)+C (t,z) ∂rectangleMeasure Lx Ly := integral_congr_ae ht
    _ = (∫ z, W (t,z)+I (t,z) ∂rectangleMeasure Lx Ly)+(∫ z, C (t,z) ∂rectangleMeasure Lx Ly) := by
      simpa only [Pi.add_apply] using integral_add (w.add i) c₀
    _ = _ := by rw [integral_add w i,K₀,add_zero,KI]

end PeriodicFisherDensity

/-- The spatial pairing with the scalar price current is the negative
scalar entropy rate, by periodic integration by parts. -/
theorem scalar_entropy_rate_eq_neg_score_work {L : ℝ} (hL : 0 ≤ L)
    (a q qx : ℝ → ℝ) (ca : ContDiff ℝ 2 a) (cq : Continuous q) (cqx : Continuous qx)
    (pa : ∀ x, 0 < a x) (pq : ∀ x, 0 < q x)
    (perA : Function.Periodic a L) (perQ : Function.Periodic q L)
    (dq : ∀ x, HasDerivAt q (qx x) x) :
    (∫ x in Icc 0 L, ((deriv (deriv a) x+deriv a x)*q x-a x*qx x^2/q x)/2) =
      -(∫ x in Icc 0 L, qx x/q x*(a x*(qx x/q x+deriv a x/a x+1)*q x/2)) := by
  let B := fun x => deriv a x+a x
  let Bx := fun x => deriv (deriv a) x+deriv a x
  let C := fun x => a x*qx x^2/q x
  have ha₁ : ContDiff ℝ 1 a := ca.of_le (by norm_num)
  have hax : ContDiff ℝ 1 (deriv a) := (show ContDiff ℝ (1+1) a from ca).deriv'
  have cb : Continuous B := hax.continuous.add ha₁.continuous
  have cbx : Continuous Bx := (hax.continuous_deriv (by simp)).add hax.continuous
  have dB (x : ℝ) : HasDerivAt B (Bx x) x :=
    ((hax.differentiable (by simp) x).hasDerivAt).add ((ha₁.differentiable (by simp) x).hasDerivAt)
  have h := periodic_ibp_Icc B Bx q qx L hL ((scalar_periodic_deriv perA).add perA) perQ dB dq cbx cqx
  have iC : IntegrableOn C (Icc 0 L) :=
    ((ha₁.continuous.mul (cqx.pow 2)).div cq (fun x => (pq x).ne')).integrableOn_Icc
  have iBx : IntegrableOn (fun x => Bx x*q x) (Icc 0 L) := (cbx.mul cq).integrableOn_Icc
  have iB : IntegrableOn (fun x => B x*qx x) (Icc 0 L) := (cb.mul cqx).integrableOn_Icc
  have e (x : ℝ) : qx x/q x*(a x*(qx x/q x+deriv a x/a x+1)*q x/2) =
      (B x*qx x+C x)/2 := by
    unfold B C
    field_simp [(pq x).ne',(pa x).ne']
    ring
  change (∫ x in Icc 0 L, (Bx x*q x-C x)/2) = _
  simp_rw [e,integral_div]
  rw [integral_sub iBx iC,integral_add iB iC,h]
  ring

end LSV
