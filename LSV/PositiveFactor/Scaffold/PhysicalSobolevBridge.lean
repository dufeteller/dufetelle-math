/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CommonLaw
import LSV.PositiveFactor.Scaffold.ExponentBudget
import LSV.Analysis.ExponentialSobolevTransport
import LSV.Heston.Model.PhysicalDensity
import LSV.SpaceTimeInverseRootChain
import LSV.RootTimeBudgets

/-! Generic exponential Sobolev transport. Adapted from the existing
Heston physical-root proof; no CIR data occur in this interface. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston
private def spaceTimeExpRoot (r : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  expRoot r (fun z : (ℝ×ℝ)×ℝ => f (z.1.1,(z.1.2,z.2))) ((w.1,w.2.1),w.2.2)

private theorem spaceTimeExpRoot_lp (κ : Measure ℝ) [SFinite κ] (r : ℝ) (hr : 0 < r)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal r) (κ.prod volume)) :
    MemLp (spaceTimeExpRoot r f) (ENNReal.ofReal r) (κ.prod volume) := by
  let e : (ℝ×ℝ)×ℝ ≃ᵐ ℝ×(ℝ×ℝ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((κ.prod (volume : Measure ℝ)).prod volume)
      (κ.prod (volume : Measure (ℝ×ℝ))) := by
    simpa only [← Measure.volume_eq_prod] using measurePreserving_prodAssoc κ
      (volume : Measure ℝ) (volume : Measure ℝ)
  exact (expRoot_lp (κ.prod (volume : Measure ℝ)) r hr (f ∘ e)
    (hm.comp e.measurable) (hf.comp_measurePreserving he)).comp_measurePreserving he.symm

private theorem expRoot_density (r : ℝ) (hr : 0 < r) (p : ℝ×(ℝ×ℝ)→ℝ) (hp : 0 ≤ p)
    (w : ℝ×(ℝ×ℝ)) :
    spaceTimeExpRoot r (fun z => (p z)^(1/r)) w = (physicalOccupationDensity p w)^(1/r) := by
  unfold spaceTimeExpRoot expRoot physicalOccupationDensity
  by_cases hy : 0 < w.2.2
  · rw [ite_eq_left hy,ite_eq_left hy]
    change w.2.2^(-(1/r))*(p (w.1,(w.2.1,Real.log w.2.2)))^(1/r) = _
    rw [Real.div_rpow (hp _) hy.le,Real.rpow_neg hy.le]
    ring
  · rw [ite_eq_right hy,ite_eq_right hy,Real.zero_rpow (by positivity : 1/r ≠ 0)]

private theorem expRoot_div_factor (r : ℝ) (h : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) :
    spaceTimeExpRoot r (fun z => Real.exp (-z.2.2)*h z) w = spaceTimeExpRoot r h w/w.2.2 := by
  unfold spaceTimeExpRoot expRoot
  by_cases hy : 0 < w.2.2
  · rw [ite_eq_left hy,ite_eq_left hy]
    change w.2.2^(-(1/r))*(Real.exp (-(Real.log w.2.2))*h (w.1,(w.2.1,Real.log w.2.2))) =
      w.2.2^(-(1/r))*h (w.1,(w.2.1,Real.log w.2.2))/w.2.2
    rw [Real.exp_neg,Real.exp_log hy]
    ring
  · rw [ite_eq_right hy,ite_eq_right hy,zero_div]

private theorem weak_derivative_congr_field {h G Y : ℝ×ℝ→ℝ} {v : ℝ×ℝ}
    (hw : HasWeakDirectionalDerivative h G v) (he : G =ᵐ[volume] Y) :
    HasWeakDirectionalDerivative h Y v := by
  refine ⟨hw.1,hw.2.1.congr he,fun φ => ?_⟩
  have hh := integral_congr_ae (he.mono (fun z hz => congrArg (fun u : ℝ => u*φ z) hz))
  exact hh.symm.trans (hw.2.2 φ)

/-- The Jacobian requires the inverse moment r only. The weighted log
root derivative is supplied by the limiting factor energy. -/
theorem positive_physical_root_transport (κ : Measure ℝ) [SFinite κ]
    (p X Y : PositiveSpaceTime → ℝ) (hpm : Measurable p) (hp0 : 0 ≤ p)
    (r : ℝ) (hr : 1 < r) (hXm : Measurable X)
    (hh : MemLp (fun w => (p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume))
    (hX : MemLp X (ENNReal.ofReal r) (κ.prod volume))
    (hY : MemLp Y (ENNReal.ofReal r) (κ.prod volume))
    (hYw : Integrable (fun w => |Real.exp (-w.2.2)*Y w|^r) (κ.prod volume))
    (hJac : Integrable (fun w => Real.exp (-r*w.2.2)*p w) (κ.prod volume))
    (hweak : ∀ᵐ t ∂κ,
      HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => X (t,z)) (1,0) ∧
      HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Y (t,z)) (0,1)) :
    let pY := physicalOccupationDensity p
    ∃ Gx Gy : PositiveSpaceTime → ℝ,
      MemLp (fun w => (pY w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
      MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧ MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
      ∀ᵐ t ∂κ,
        HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1) := by
  intro pY
  let h := fun w => (p w)^(1/r)
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  let hm := hpm.pow_const (1/r)
  let Y' := hY.aestronglyMeasurable.mk Y
  have hYm : Measurable Y' := hY.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hYY : Y =ᵐ[κ.prod volume] Y' := hY.aestronglyMeasurable.ae_eq_mk
  let E := fun w : ℝ×(ℝ×ℝ) => Real.exp (-w.2.2)
  have hEm : Measurable E := by dsimp [E]; fun_prop
  have hEhI : Integrable (fun w => |E w*h w|^r) (κ.prod volume) := by
    apply hJac.congr
    apply ae_of_all
    intro w
    have hpw := hp0 w
    change Real.exp (-r*w.2.2)*p w = |Real.exp (-w.2.2)*(p w)^(1/r)|^r
    rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.rpow_nonneg hpw _),
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hpw _),← Real.rpow_mul hpw,
      one_div_mul_cancel hr0.ne',Real.rpow_one,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,show -w.2.2*r = -r*w.2.2 by ring]
  have hEh := memLp_of_integrable_abs_rpow _ r hr0 (hEm.mul hm).aestronglyMeasurable hEhI
  have hEY := memLp_of_integrable_abs_rpow (fun w => E w*Y' w) r hr0
    (hEm.mul hYm).aestronglyMeasurable (hYw.congr (hYY.mono (fun w hw => by
      change |E w*Y w|^r = |E w*Y' w|^r
      rw [hw])))
  let F := fun w => E w*(Y' w-(1/r)*h w)
  have hFm : Measurable F := hEm.mul (hYm.sub (measurable_const.mul hm))
  have hF : MemLp F (ENNReal.ofReal r) (κ.prod volume) := by
    have he : (fun w => E w*Y' w-(1/r)*(E w*h w)) = F := by ext w; dsimp [F]; ring
    rw [← he]
    exact hEY.sub (hEh.const_smul (1/r))
  let Gx := spaceTimeExpRoot r X
  let Gy := spaceTimeExpRoot r F
  let H := spaceTimeExpRoot r h
  have he (w : ℝ×(ℝ×ℝ)) : H w = (pY w)^(1/r) :=
    expRoot_density r hr0 p hp0 w
  have hH := spaceTimeExpRoot_lp κ r hr0 h hm hh
  have hGx := spaceTimeExpRoot_lp κ r hr0 X hXm hX
  have hGy := spaceTimeExpRoot_lp κ r hr0 F hFm hF
  have hδr : MemLp (fun w => H w/w.2.2) (ENNReal.ofReal r) (κ.prod volume) := by
    have h := spaceTimeExpRoot_lp κ r hr0 _ (hEm.mul hm) hEh
    convert h using 1
    ext w
    exact (expRoot_div_factor r _ w).symm
  refine ⟨Gx,Gy,MemLp.ae_eq (ae_of_all _ he) hH,hGx,hGy,?_⟩
  filter_upwards [hweak,Measure.ae_ae_of_ae_prod hYY,memLp_spatial_fibres κ H r hr hH,
    memLp_spatial_fibres κ Gx r hr hGx,memLp_spatial_fibres κ Gy r hr hGy,
    memLp_spatial_fibres κ (fun w => H w/w.2.2) r hr hδr] with t hw hy hHt hxt hyt hbt
  have hmT : Measurable (fun z : ℝ×ℝ => (t,z)) := measurable_const.prodMk measurable_id
  have hYM : Measurable (fun z => Y' (t,z)) := hYm.comp hmT
  have hw' := exp_root_weak_derivatives r hr (fun z => h (t,z)) (fun z => X (t,z)) (fun z => Y' (t,z))
    (hm.comp hmT) (hXm.comp hmT) hYM hw.1 (weak_derivative_congr_field hw.2 hy)
    hHt.1 hxt.1 hyt.1 hbt.1
  have hfields : HasWeakDirectionalDerivative (fun z => H (t,z)) (fun z => Gx (t,z)) (1,0) ∧
      HasWeakDirectionalDerivative (fun z => H (t,z)) (fun z => Gy (t,z)) (0,1) := hw'
  simpa only [he] using hfields


end
end LSV.PositiveFactor.Scaffold
