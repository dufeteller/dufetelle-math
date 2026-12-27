/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungSpace

/-!
# Polish structure and measurable lifting of conditional laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Rigidity (State Admissible)

namespace Sample


section
local instance : MetricSpace (ProbabilityMeasure ℝ) :=
  TopologicalSpace.metrizableSpaceMetric _
local instance : MetricSpace Sample := .induced state injective inferInstance

local instance : ProperSpace Sample := by
  constructor
  intro a R
  apply (sublevel (a.mean + R)).of_isClosed_subset Metric.isClosed_closedBall
  intro b hb
  have hh : dist b.mean a.mean ≤ R := (le_max_right _ _).trans
    (show max (dist b.law a.law) (dist b.mean a.mean) ≤ R from hb)
  rw [Real.dist_eq] at hh
  change b.mean ≤ a.mean + R
  linarith [(abs_le.mp hh).2]

instance : PolishSpace Sample := by infer_instance
end

theorem measure_measurable : Measurable (fun z : Sample => (z.law : Measure ℝ)) :=
  LSV.narrowContinuous_toMeasure_measurable law law_continuous

theorem state_measurable : Measurable state :=
  by
    have hm : Measurable law := measure_measurable.subtype_mk
    exact hm.prodMk mean_continuous.measurable

def record (z : State) : (ℚ → ℝ≥0∞) × ℝ :=
  (fun r => (z.1 : Measure ℝ) (Iic (r:ℝ)),z.2)

theorem record_measurable : Measurable record :=
  by
    refine Measurable.prodMk ?_ measurable_snd
    apply Measurable.of_eval
    intro q
    exact (Measure.measurable_coe measurableSet_Iic).comp
      (measurable_subtype_coe.comp measurable_fst)

theorem record_injective : Function.Injective record := by
  intro z w h
  refine Prod.ext (ProbabilityMeasure.toMeasure_injective ?_) (by exact (congrArg Prod.snd h : (record z).2 = (record w).2))
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans
    Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ (by simp)
  intro s hs
  obtain ⟨q,hq⟩ := mem_iUnion.mp hs
  rw [mem_singleton_iff.mp hq]
  exact congrFun (congrArg Prod.fst h) q

theorem lift_measurable {α : Type*} [MeasurableSpace α] {f : α → Sample}
    (h : Measurable (fun z => (f z).state)) : Measurable f := by
  have he := (record_measurable.comp state_measurable).measurableEmbedding
    (record_injective.comp injective)
  exact he.measurable_comp_iff.mp (record_measurable.comp h)

end Sample

end FirstMoment

end
end LSV.Calibration.CIR
