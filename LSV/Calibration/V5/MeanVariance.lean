/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.WeakSolution
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Expected calibrated instantaneous variance and the scalar price law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (measurable_cylinderPoint)

namespace Solution
variable {d : Data} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {H : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  (S : Solution H B μ Q)

def instantaneous (t : ℝ) (z : Paths d.T) := d.variance S.p (t,observe d t z)

theorem expected_variance (hc : S.Calibrated) :
    ∀ᵐ t ∂d.scalarModel.clock, Integrable (S.instantaneous t) S.law.toMeasure ∧
      (∫ z, S.instantaneous t z ∂S.law.toMeasure) =
        ∫ x, d.a (t,x) ∂(Q t : Measure ℝ) := by
  have hv : Measurable (d.variance S.p) :=
    (d.measurable_effective S.equation.measurable).comp measurable_cylinderPoint
  have hh := S.characteristics.1
  rw [← S.path.occupation] at hh
  have hi := (integrable_map_measure hv.aestronglyMeasurable
    (Equation.PathLaw.sample_measurable d).aemeasurable).mp hh
  filter_upwards [ae_restrict_mem measurableSet_Icc,hc.2.2.2,hi.prod_right_ae] with t ht he hu
  change t ∈ Icc 0 d.T at ht
  let X := fun z : Paths d.T => (observe d t z).1
  let V := fun z : Paths d.T => d.V (t,observe d t z)
  let f := fun z => d.a (t,X z) / d.physical S.p (t,X z)
  have ho : Measurable (observe d t) := ContinuousMap.measurable_eval _
  have hx : Measurable X := ho.fst
  have ha : Measurable (fun x => d.a (t,x)) := d.ma.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable[MeasurableSpace.comap X inferInstance] f := (ha.div (hc.1.comp (measurable_const.prodMk
    measurable_id))).comp (comap_measurable X)
  have hg : f*V = S.instantaneous t := by
    funext z
    rw [instantaneous,← hc.2.2.1]
    simp only [Pi.mul_apply,f,V,X]
    ring
  have hj : Integrable (f*V) S.law.toMeasure := hg.symm ▸
    (show Integrable (S.instantaneous t) S.law.toMeasure from hu)
  have hk : S.law.toMeasure[f*V | MeasurableSpace.comap X inferInstance] =ᵐ[S.law.toMeasure] fun z => d.a (t,X z) := by
    refine (condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hj he.1).trans ?_
    filter_upwards [he.2.2] with z hz
    change d.physical S.p (t,X z) = S.law.toMeasure[V | MeasurableSpace.comap X inferInstance] z at hz
    rw [Pi.mul_apply,← hz]
    exact div_mul_cancel₀ _ (hc.2.1 _).ne'
  have hp : S.law.toMeasure.map X = (Q t : Measure ℝ) := by
    change S.law.toMeasure.map (Prod.fst ∘ observe d t) = _
    rw [← Measure.map_map measurable_fst ho,S.observe_law t ht,
      ← ProbabilityMeasure.toMeasure_map,S.equation.price t ht]
  refine ⟨hu,?_⟩
  rw [← hp,integral_map hx.aemeasurable ha.aestronglyMeasurable,← integral_congr_ae hk,
    integral_condExp hx.comap_le,hg]

end Solution


end
end LSV.Calibration.V5
