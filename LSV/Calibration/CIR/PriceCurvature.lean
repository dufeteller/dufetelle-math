/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceIntegration

/-!
# Integrability and evaluation of the pure price part of the entropy generator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

def bend (x : ℝ) :=
  (∫ y, (A.slice (t,v,x)).u y * (y*A.testXX (t,v,x) y) ∂ray)/A.M (t,v,x)

def pricePart (a x : ℝ) := a/2*(A.bend t v x - A.current t v x)

theorem bend_continuous : Continuous (A.bend t v) := by
  let P := A.priceProbe t v
  obtain ⟨B,hB,h⟩ := P.bound
  have hl : Continuous (fun x => ((t,v,x) : Inputs ι)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh (y : ℝ) : Continuous (fun r => P.d r y) :=
    continuous_const.mul ((((jet_continuous (V5.dx ∘ V5.dx ∘ A.test) y).comp hl).sub
      (A.continuous_slopeXX.comp hl)).div_const t.val)
  exact ((((A.horizontal t v).var x).mean P.d P.md (fun y _ => (hh y).continuousAt)
    (fun z y hy => (h z y hy).2))).div (A.M_continuous.comp hl).continuousAt (A.M_pos _).ne'

theorem bend_compact : HasCompactSupport (A.bend t v) := by
  apply HasCompactSupport.intro A.support_compact
  intro x hx
  have he : (∫ y, (A.slice (t,v,x)).u y * (y*A.testXX (t,v,x) y) ∂ray) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [A.testXX_outside t v hx hy,mul_zero,Pi.zero_apply]
  rw [bend,he,zero_div]

theorem pricePart_integrable {d : V5.Data} (H : V5.Target d)
    (Q : ProbabilityMeasure ℝ) {s : ℝ} (hs : s ∈ Ioc 0 d.T) :
    Integrable (fun x => A.pricePart t v (d.a (s,x)) x) (Q : Measure ℝ) := by
  have hc := (A.bend_continuous t v).sub (A.current_smooth t v).continuous
  have hk := (A.bend_compact t v).sub (A.current_compact t v)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  refine Integrable.of_bound ((((d.ma.comp
    (measurable_const.prodMk measurable_id)).div_const (2:ℝ)).mul
      hc.measurable).aestronglyMeasurable) (H.amax/2*B) (ae_of_all _ fun x => ?_)
  rw [pricePart,norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (H.abs_le _ (Ioc_subset_Icc_self hs) x) (by norm_num))
      (hB x) (norm_nonneg _) (half_pos H.amax_pos).le

theorem jets_integrable (x : ℝ) :
    let w : Inputs ι := (t,v,x)
    Integrable (fun y => (A.slice w).u y * (y*A.testX w y)) ray ∧
    Integrable (fun y => (A.slice w).u y * (y*A.testXX w y)) ray := by
  intro w
  obtain ⟨B,hB,h⟩ := A.price_test_bound t v
  simp only [← mul_assoc]
  constructor
  · exact (A.M_integrable w).mul_bdd (c := B)
      (((jet_measurable _ _).sub measurable_const).div_const _).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (h x y hy).1)
  exact (A.M_integrable w).mul_bdd (c := B)
    (((jet_measurable _ _).sub measurable_const).div_const _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (h x y hy).2)

def priceTerm (a x y : ℝ) :=
  a*y/A.M (t,v,x)/2 * (A.testXX (t,v,x) y - A.testX (t,v,x) y)

theorem priceTerm_integral (a x : ℝ) :
    let w : Inputs ι := (t,v,x)
    Integrable (fun y => (A.slice w).u y * A.priceTerm t v a x y) ray ∧
    (∫ y, (A.slice w).u y * A.priceTerm t v a x y ∂ray) = A.pricePart t v a x := by
  intro w
  have he : (fun y => (A.slice w).u y * A.priceTerm t v a x y) = fun y =>
      a/2/A.M w * ((A.slice w).u y * (y*A.testXX w y) - (A.slice w).u y * (y*A.testX w y)) := by
    funext y
    unfold priceTerm w
    ring
  obtain ⟨hi,hj⟩ := A.jets_integrable t v x
  rw [he]
  refine ⟨(hj.sub hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hj hi,pricePart,bend,current,Curve.quotient,Curve.average]
  dsimp only [priceProbe,horizontal,Slice.M,Stage.M,w]
  ring

end Stage

end
end LSV.Calibration.CIR
