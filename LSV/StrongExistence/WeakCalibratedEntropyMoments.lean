/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicEntropyMoment
import LSV.StrongExistence.WeakRelativeSpatialPairing
import LSV.StrongExistence.EntropyRootConvergence

/-! The conditional moment and the weak logarithmic derivatives of a
density with finite Fisher energy, as used in §15.7. -/

open MeasureTheory Set Filter
open LSV.CommonMarginal
open scoped ENNReal ContDiff

noncomputable section

namespace LSV

/-- The conditional variance moment lies between the variance bounds,
for the actual positive marginal of any nonnegative integrable density. -/
theorem conditionalVarianceMoment_mem_Icc {T Lx Ly : ℝ}
    (u v : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × ℝ → ℝ) {m V q₀ : ℝ}
    (h₀ : 0 < q₀) (hqb : ∀ᵐ tx ∂activePriceMeasure T Lx, q₀ ≤ q tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly u tx.1 tx.2=q tx)
    (hv : ∀ᵐ w ∂activeRectMeasure T Lx Ly, v w ∈ Icc m V)
    (hpi : Integrable u (activeRectMeasure T Lx Ly))
    (hn : 0 ≤ᵐ[activeRectMeasure T Lx Ly] u)
    (hvi : Integrable (fun w => v w*u w) (activeRectMeasure T Lx Ly)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*u (tx.1,(tx.2,y)))/q tx ∈ Icc m V := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  have hp := e.integrable_comp_of_integrable hpi
  have hi := e.integrable_comp_of_integrable hvi
  have hn := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hn)
  have hv' := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hv)
  filter_upwards [hqb,hq,hp.prod_right_ae,hi.prod_right_ae,hn,hv']
    with tx hqb hq hpi hvi hn hv
  let P := fun y => u (tx.1,(tx.2,y))
  let C := fun y => v (tx.1,(tx.2,y))*P y
  have hpi : Integrable P ν := hpi
  have hvi : Integrable C ν := hvi
  have hq' : (∫ y, P y ∂ν)=q tx := hq
  have hqpos := h₀.trans_le hqb
  have low := integral_mono_ae (hpi.const_mul m) hvi (by
    filter_upwards [hn,hv] with y hn hv
    exact mul_le_mul_of_nonneg_right hv.1 hn)
  have up := integral_mono_ae hvi (hpi.const_mul V) (by
    filter_upwards [hn,hv] with y hn hv
    exact mul_le_mul_of_nonneg_right hv.2 hn)
  rw [integral_const_mul,hq'] at low up
  exact ⟨(le_div_iff₀ hqpos).2 low,(div_le_iff₀ hqpos).2 up⟩

/-- The spatial Sobolev hypotheses on the density in Definition 15.11.
The weak gradients here are those of its square root. -/
structure PeriodicFisherDensity (T Lx Ly : ℝ) where
  density : ℝ × (ℝ × ℝ) → ℝ
  rootPriceDerivative : ℝ × (ℝ × ℝ) → ℝ
  rootFactorDerivative : ℝ × (ℝ × ℝ) → ℝ
  nonnegative : 0 ≤ᵐ[activeRectMeasure T Lx Ly] density
  density_L2 : MemLp density 2 (activeRectMeasure T Lx Ly)
  rootPrice_L2 : MemLp rootPriceDerivative 2 (activeRectMeasure T Lx Ly)
  rootFactor_L2 : MemLp rootFactorDerivative 2 (activeRectMeasure T Lx Ly)
  rootPrice_weak : HasPeriodicSpaceTimeWeakDerivative T Lx Ly
    (fun z => Real.sqrt (density z)) rootPriceDerivative (1,0)
  rootFactor_weak : HasPeriodicSpaceTimeWeakDerivative T Lx Ly
    (fun z => Real.sqrt (density z)) rootFactorDerivative (0,1)

namespace PeriodicFisherDensity

variable {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)

def root (w : ℝ × (ℝ × ℝ)) : ℝ := Real.sqrt (p.density w)

def priceDerivative (w : ℝ × (ℝ × ℝ)) : ℝ := 2*p.root w*p.rootPriceDerivative w

def factorDerivative (w : ℝ × (ℝ × ℝ)) : ℝ := 2*p.root w*p.rootFactorDerivative w

theorem root_L2 : MemLp p.root 2 (activeRectMeasure T Lx Ly) :=
  density_sqrt_memLp_two (p.density_L2.integrable (by norm_num)) p.nonnegative

theorem density_gradients (hx : 0 < Lx) (hy : 0 < Ly) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1) ∧
    ∀ᵐ w ∂activeRectMeasure T Lx Ly, p.density w=0 → p.rootPriceDerivative w=0 ∧ p.rootFactorDerivative w=0 :=
  periodic_entropy_density_gradients hx hy _ _ _ p.nonnegative p.rootPrice_weak p.rootFactor_weak
    p.root_L2 p.rootPrice_L2 p.rootFactor_L2

def varianceNumerator (v : ℝ × (ℝ × ℝ) → ℝ) (tx : ℝ × ℝ) : ℝ :=
  ∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))

def varianceNumeratorDerivative (v Vx : ℝ × (ℝ × ℝ) → ℝ) (tx : ℝ × ℝ) : ℝ :=
  ∫ y in Icc 0 Ly, v (tx.1,(tx.2,y))*p.priceDerivative (tx.1,(tx.2,y))+
    Vx (tx.1,(tx.2,y))*p.density (tx.1,(tx.2,y))

/-- The actual conditional moment of this density, with its prescribed
price marginal. -/
def varianceMoment (v : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  p.varianceNumerator v tx/q tx

def varianceMomentDerivative (v Vx : ℝ × (ℝ × ℝ) → ℝ) (q qx : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  p.varianceNumeratorDerivative v Vx tx/q tx-p.varianceMoment v q tx*(qx tx/q tx)

def varianceMomentLogDerivative
    (v Vx : ℝ × (ℝ × ℝ) → ℝ) (q qx : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  p.varianceMomentDerivative v Vx q qx tx/p.varianceMoment v q tx

/-- The tilted mean of the variance's logarithmic price derivative,
written after cancelling the same variance factor in the tilt. -/
def tiltedVarianceLogDerivative (v Vx : ℝ × (ℝ × ℝ) → ℝ) (tx : ℝ × ℝ) : ℝ :=
  p.varianceNumerator Vx tx/p.varianceNumerator v tx

def centeredMomentDerivative (v Vx : ℝ × (ℝ × ℝ) → ℝ) (q qx : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  p.varianceMomentLogDerivative v Vx q qx tx-p.tiltedVarianceLogDerivative v Vx tx

/-- Nonnegative densities preserve the two coefficient bounds in their
conditional moment. The same marginal is used on both sides. -/
theorem varianceMoment_mem_Icc (v : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × ℝ → ℝ) {m V q₀ : ℝ}
    (h₀ : 0 < q₀) (hqb : ∀ᵐ tx ∂activePriceMeasure T Lx, q₀ ≤ q tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly p.density tx.1 tx.2=q tx)
    (hv : ∀ᵐ w ∂activeRectMeasure T Lx Ly, v w ∈ Icc m V)
    (hvi : Integrable (fun w => v w*p.density w) (activeRectMeasure T Lx Ly)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx, p.varianceMoment v q tx ∈ Icc m V := by
  exact conditionalVarianceMoment_mem_Icc p.density v q h₀ hqb hq hv
    (p.density_L2.integrable (by norm_num)) p.nonnegative hvi

/-- The weak density determines the Sobolev logarithmic derivative of its
own conditional moment from the Fisher estimate and the common marginal. -/
theorem varianceMoment_sobolev (hx : 0 < Lx) (hy : 0 < Ly)
    (v Vx : ℝ × (ℝ × ℝ) → ℝ) (q qx : ℝ × ℝ → ℝ) {m V q₀ q₁ B₀ : ℝ}
    (hm : 0 < m) (hq₀ : 0 < q₀) (hq₁ : 0 ≤ q₁)
    (hv : ∀ t ∈ Icc 0 T, ∀ y, ContDiff ℝ 1 (fun x => v (t,(x,y))) ∧
      Function.Periodic (fun x => v (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => v (t,(z,y))) (Vx (t,(x,y))) x)
    (hvb : MemLp v ∞ (activeRectMeasure T Lx Ly))
    (hVxb : MemLp Vx ∞ (activeRectMeasure T Lx Ly))
    (hvr : ∀ᵐ w ∂activeRectMeasure T Lx Ly, v w ∈ Icc m V)
    (cQ : AEStronglyMeasurable q (activePriceMeasure T Lx))
    (cQx : AEStronglyMeasurable qx (activePriceMeasure T Lx))
    (hQx : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => q (t,x)) (fun x => qx (t,x)))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly p.density tx.1 tx.2=q tx)
    (hb : ∀ᵐ tx ∂activePriceMeasure T Lx, q tx ∈ Icc q₀ q₁ ∧ |qx tx/q tx| ≤ B₀) :
    (∀ᵐ tx ∂activePriceMeasure T Lx, p.varianceMoment v q tx ∈ Icc m V) ∧
    (∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => p.varianceMoment v q (t,x)) (fun x => p.varianceMomentDerivative v Vx q qx (t,x)) ∧
      HasPeriodicIntervalWeakDerivative Lx (fun x => Real.log (p.varianceMoment v q (t,x)))
        (fun x => p.varianceMomentLogDerivative v Vx q qx (t,x))) ∧
    MemLp (p.varianceMomentDerivative v Vx q qx) 2 (activePriceMeasure T Lx) ∧
    MemLp (fun tx => Real.log (p.varianceMoment v q tx)) 2 (activePriceMeasure T Lx) ∧
    MemLp (p.varianceMomentLogDerivative v Vx q qx) 2 (activePriceMeasure T Lx) := by
  have hbq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly p.density tx.1 tx.2≤q₁ := by
    filter_upwards [hq,hb] with tx hq' hb'
    rw [hq']
    exact hb'.1.2
  obtain ⟨hA,hD,hN⟩ := CommonMarginal.periodic_variance_numerator_weak_sqrt hx hy
    v Vx p.density p.rootPriceDerivative q₁ hq₁ hv hvb hVxb p.density_L2 p.nonnegative
    p.root_L2 p.rootPrice_L2 (p.density_gradients hx hy).1 hbq
  have hM := p.varianceMoment_mem_Icc v q hq₀ (hb.mono (fun _ hw => hw.1.1)) hq hvr
    ((hvb.mul (r := 2) p.density_L2).integrable (by norm_num))
  have hs : ∀ᵐ tx ∂activePriceMeasure T Lx, q₀ ≤ q tx ∧
      p.varianceNumerator v tx/q tx ∈ Icc m V ∧ |qx tx/q tx| ≤ B₀ :=
    (hb.and hM).mono (fun _ hw => ⟨hw.1.1.1,hw.2,hw.1.2⟩)
  exact ⟨hM,CommonMarginal.periodic_entropy_moment_derivative hx hm hq₀
    (p.varianceNumerator v) (p.varianceNumeratorDerivative v Vx) q qx hD hN hQx
    hA.aestronglyMeasurable cQ cQx hs⟩

/-- The covariance correction (n) in (15.34) is bounded by the
variance derivative bound divided by the positive lower bound of v. -/
theorem tiltedVarianceLogDerivative_memLp_top (v Vx : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × ℝ → ℝ)
    {m V q₀ Bx : ℝ} (hm : 0 < m) (hq₀ : 0 < q₀)
    (hqb : ∀ᵐ tx ∂activePriceMeasure T Lx, q₀ ≤ q tx)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly p.density tx.1 tx.2=q tx)
    (hvr : ∀ᵐ w ∂activeRectMeasure T Lx Ly, v w ∈ Icc m V)
    (hxb : ∀ᵐ w ∂activeRectMeasure T Lx Ly, |Vx w|≤Bx)
    (hi : Integrable (fun w => v w*p.density w) (activeRectMeasure T Lx Ly))
    (hxi : Integrable (fun w => Vx w*p.density w) (activeRectMeasure T Lx Ly)) :
    MemLp (p.tiltedVarianceLogDerivative v Vx) ∞ (activePriceMeasure T Lx) := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  have hp := e.integrable_comp_of_integrable (p.density_L2.integrable (by norm_num))
  have hi' := e.integrable_comp_of_integrable hi
  have hxi' := e.integrable_comp_of_integrable hxi
  have hXm : AEStronglyMeasurable (p.varianceNumerator Vx) (activePriceMeasure T Lx) :=
    hxi'.aestronglyMeasurable.integral_prod_right'
  have hVm : AEStronglyMeasurable (p.varianceNumerator v) (activePriceMeasure T Lx) :=
    hi'.aestronglyMeasurable.integral_prod_right'
  have hme : AEStronglyMeasurable (p.tiltedVarianceLogDerivative v Vx) (activePriceMeasure T Lx) :=
    (hXm.aemeasurable.div hVm.aemeasurable).aestronglyMeasurable
  apply memLp_top_of_bound hme (Bx/m)
  have hn := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae p.nonnegative)
  have hv := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hvr)
  have hb := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae hxb)
  filter_upwards [hqb,hq,hp.prod_right_ae,hi'.prod_right_ae,hxi'.prod_right_ae,hn,hv,hb]
    with tx hqb hq hpi hvi hvxi hn hv hb
  let P := fun y => p.density (tx.1,(tx.2,y))
  let C := fun y => v (tx.1,(tx.2,y))*P y
  let X := fun y => Vx (tx.1,(tx.2,y))*P y
  have hpi : Integrable P ν := hpi
  have hvi : Integrable C ν := hvi
  have hxi : Integrable X ν := hvxi
  have hq' : (∫ y, P y ∂ν)=q tx := hq
  have hqpos := hq₀.trans_le hqb
  have hV : m*q tx ≤ p.varianceNumerator v tx := by
    have low := integral_mono_ae (hpi.const_mul m) hvi (by
      filter_upwards [hn,hv] with y hn hv
      exact mul_le_mul_of_nonneg_right hv.1 hn)
    rwa [integral_const_mul,hq'] at low
  have hX : |p.varianceNumerator Vx tx| ≤ Bx*q tx := by
    change |∫ y, X y ∂ν| ≤ Bx*q tx
    have hh := integral_mono_ae hxi.abs (hpi.const_mul Bx) (by
      filter_upwards [hn,hb] with y hn hb
      change |Vx (tx.1,(tx.2,y))*P y| ≤ Bx*P y
      change 0 ≤ P y at hn
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right hb hn)
    rw [integral_const_mul,hq'] at hh
    exact abs_integral_le_integral_abs.trans hh
  have hBx : 0 ≤ Bx := by
    by_contra hn'
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hn') hqpos
    exact hneg.not_ge ((abs_nonneg _).trans hX)
  have hA := (mul_pos hm hqpos).trans_le hV
  rw [Real.norm_eq_abs,tiltedVarianceLogDerivative,abs_div,abs_of_pos hA]
  apply (div_le_iff₀ hA).2
  refine hX.trans ?_
  have h := mul_le_mul_of_nonneg_left hV (div_nonneg hBx hm.le)
  convert h using 1
  field_simp [hm.ne']


/-- A square-integrable price-time multiplier times the root of the
weak density is square integrable on the full cylinder. -/
theorem root_price_multiplier_memLp_two (g : ℝ × ℝ → ℝ) (Q : ℝ)
    (hg : MemLp g 2 (activePriceMeasure T Lx))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx, priceMarginalDensity Ly p.density tx.1 tx.2≤Q) :
    MemLp (fun w => g (w.1,w.2.1)*p.root w) 2 (activeRectMeasure T Lx Ly) := by
  let ν := volume.restrict (Icc (0:ℝ) Ly)
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) ν
  let P := fun (w : (ℝ × ℝ) × ℝ) => p.density (w.1.1,(w.1.2,w.2))
  have hi : Integrable P ((activePriceMeasure T Lx).prod ν) :=
    e.integrable_comp_of_integrable (p.density_L2.integrable (by norm_num))
  have hn : 0 ≤ᵐ[(activePriceMeasure T Lx).prod ν] P :=
    e.quasiMeasurePreserving.ae p.nonnegative
  let R := fun (w : (ℝ × ℝ) × ℝ) => Real.sqrt (P w)
  have hc : MemLp (fun w => g w.1*R w) 2 ((activePriceMeasure T Lx).prod ν) := by
    have hme : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => g w.1*R w)
        ((activePriceMeasure T Lx).prod ν) :=
      hg.aestronglyMeasurable.comp_fst.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    apply (memLp_two_iff_integrable_sq hme).2
    have h := CommonMarginal.integrable_fibre_weighted (fun tx => (g tx)^2) P Q
      hg.integrable_sq hi.aestronglyMeasurable hn hi.prod_right_ae hq
    apply h.congr
    filter_upwards [hn] with w hw
    change (g w.1)^2*P w=(g w.1*R w)^2
    rw [mul_pow,Real.sq_sqrt hw]
  exact hc.comp_measurePreserving e.symm

end PeriodicFisherDensity

end LSV
