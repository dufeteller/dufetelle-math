/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeSpatialPairing
import LSV.WeakTorusCalibratedQuotient

/-! Spatial weak product and quotient rules for the calibrated fluxes.
The time dependence of the conditional moment is a parameter in these
rules. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- Differentiate the price flux normalized by the conditional moment.
The weak derivative of the positive denominator is written as the
denominator times its logarithmic derivative. -/
theorem periodic_price_weak_flux_derivative {T Lx Ly m : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hm : 0 < m)
    (f fx p G : ℝ × (ℝ × ℝ) → ℝ) (M mLog : ℝ × ℝ → ℝ)
    (hf : ∀ t ∈ Icc 0 T, ∀ y, ContDiff ℝ 1 (fun x => f (t,(x,y))) ∧
      Function.Periodic (fun x => f (t,(x,y))) Lx ∧
      ∀ x, HasDerivAt (fun z => f (t,(z,y))) (fx (t,(x,y))) x)
    (hp : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (1,0))
    (hM : ∀ᵐ t ∂activeTimeMeasure T, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (t,x)) (fun x => M (t,x)*mLog (t,x)))
    (hmM : ∀ᵐ tx ∂activePriceMeasure T Lx, m ≤ M tx)
    (hi : Integrable (fun w => f w*p w/M (w.1,w.2.1)) (activeRectMeasure T Lx Ly))
    (hD : Integrable (fun w => ((fx w-f w*mLog (w.1,w.2.1))*p w+f w*G w)/M (w.1,w.2.1))
      (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => f w*p w/M (w.1,w.2.1))
      (fun w => ((fx w-f w*mLog (w.1,w.2.1))*p w+f w*G w)/M (w.1,w.2.1)) (1,0) := by
  refine periodic_price_weak_of_fibres _ _ hi hD ?_
  have hMt : ∀ᵐ ty ∂activePriceMeasure T Ly, HasPeriodicIntervalWeakDerivative Lx
      (fun x => M (ty.1,x)) (fun x => M (ty.1,x)*mLog (ty.1,x)) :=
    Measure.quasiMeasurePreserving_fst.ae hM
  have hmMt : ∀ᵐ ty ∂activePriceMeasure T Ly, ∀ᵐ x ∂volume.restrict (Icc 0 Lx), m ≤ M (ty.1,x) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hmM)
  have ht : ∀ᵐ ty ∂activePriceMeasure T Ly, ty.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ ht => Ioc_subset_Icc_self ht))
  filter_upwards [periodic_price_full_weak_fibres T Lx Ly hx hy p G hp,hMt,hmMt,ht]
    with ty hp hM hpos ht
  obtain ⟨cf,pf,df⟩ := hf ty.1 ht ty.2
  have wf := periodic_interval_weak_of_ac Lx hx _ _ (fun x => f (ty.1,(x,ty.2)))
    Filter.EventuallyEq.rfl cf.contDiffOn.absolutelyContinuousOnInterval
    (by simpa only [zero_add] using pf 0) (ae_of_all _ df)
  refine ((wf.mul hp hx).div hM hx m hm hpos).congr Filter.EventuallyEq.rfl ?_
  filter_upwards [hpos] with x hx'
  have hn := (hm.trans_le hx').ne'
  change ((fx (ty.1,(x,ty.2))*p (ty.1,(x,ty.2))+f (ty.1,(x,ty.2))*G (ty.1,(x,ty.2)))*M (ty.1,x)-
      (f (ty.1,(x,ty.2))*p (ty.1,(x,ty.2)))*(M (ty.1,x)*mLog (ty.1,x)))/(M (ty.1,x))^2 =
    ((fx (ty.1,(x,ty.2))-f (ty.1,(x,ty.2))*mLog (ty.1,x))*p (ty.1,(x,ty.2))+
      f (ty.1,(x,ty.2))*G (ty.1,(x,ty.2)))/M (ty.1,x)
  field_simp [hn]
  ring

/-- A factor derivative differentiates the smooth numerator and the
density. Multipliers depending on time and price alone are constant
on each factor fibre. -/
theorem periodic_factor_weak_flux_derivative {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (f fy p G : ℝ × (ℝ × ℝ) → ℝ) (b : ℝ × ℝ → ℝ)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, ContDiff ℝ 1 (fun y => f (t,(x,y))) ∧
      Function.Periodic (fun y => f (t,(x,y))) Ly ∧
      ∀ y, HasDerivAt (fun z => f (t,(x,z))) (fy (t,(x,y))) y)
    (hp : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p G (0,1))
    (hi : Integrable (fun w => b (w.1,w.2.1)*(f w*p w)) (activeRectMeasure T Lx Ly))
    (hD : Integrable (fun w => b (w.1,w.2.1)*(fy w*p w+f w*G w)) (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => b (w.1,w.2.1)*(f w*p w))
      (fun w => b (w.1,w.2.1)*(fy w*p w+f w*G w)) (0,1) := by
  refine periodic_factor_weak_of_fibres _ _ hi hD ?_
  have ht : ∀ᵐ tx ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ ht => Ioc_subset_Icc_self ht))
  filter_upwards [periodic_factor_full_weak_fibres T Lx Ly hx hy p G hp,ht] with tx hp ht
  obtain ⟨cf,pf,df⟩ := hf tx.1 ht tx.2
  have wb : HasPeriodicIntervalWeakDerivative Ly (fun _ => b tx) (fun _ => 0) :=
    periodic_interval_weak_of_smooth Ly hy _ _ contDiff_const
      (fun y => hasDerivAt_const y (b tx)) rfl
  have wf := periodic_interval_weak_of_ac Ly hy _ _ (fun y => f (tx.1,(tx.2,y)))
    Filter.EventuallyEq.rfl cf.contDiffOn.absolutelyContinuousOnInterval
    (by simpa only [zero_add] using pf 0) (ae_of_all _ df)
  refine (wb.mul (wf.mul hp hy) hy).congr Filter.EventuallyEq.rfl ?_
  exact ae_of_all _ (fun y => by simp)

end LSV
