/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FactorDrivers

/-!
# Scalar comparison with the first Brownian coordinate alone
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (Point Cylinder integral_version martingale_completed)
open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
namespace FactorDrivers
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}


def reverse {T : ℝ} (W : Ω → Paths T) (o : Ω) : Paths T :=
  ⟨fun t => (W o t).swap,continuous_swap.comp (W o).continuous⟩

omit [IsProbabilityMeasure ν] in
theorem pair_swap (hw : BrownianPair d ν ℱ W) : BrownianPair (independent d) ν ℱ (reverse W) := by
  refine ⟨hw.second,hw.first,fun s t hst => ?_,fun s t hst => ?_⟩
  · exact indep_of_indep_of_le_right (hw.independent s t hst)
      ((measurable_swap.comp (comap_measurable (fun o => W o t-W o s))).comap_le)
  · have hh := hw.increments s t hst
    have hm : Measurable (fun o => W o t-W o s) :=
      ((hw.adapted t).mono (ℱ.le t) le_rfl).sub ((hw.adapted s).mono (ℱ.le s) le_rfl)
    refine ⟨(measurable_swap.comp hm).aemeasurable,?_⟩
    change ν.map (Prod.swap ∘ (fun o => W o t-W o s)) = _
    have swap_id (v : ℝ≥0) :
        ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Prod.swap =
          (gaussianReal 0 v).prod (gaussianReal 0 v) := Measure.prod_swap
    rw [← Measure.map_map measurable_swap hm,hh.map_eq]
    exact swap_id _

theorem scalar (hc : relativeCompletedFiltration ν ℱ = ℱ) (hw : BrownianPair d ν ℱ W)
    (hX : Driven S ν ℱ X W) :
    FactorEquation (independent d) ν ℱ X (reverse W) := by
  obtain ⟨J,K,L,_,_,hl,he⟩ := hX
  obtain ⟨N,hn,h₀⟩ := brownian_zero_local_integral (d := pathHorizon d.T) (hT := d.T_pos)
    hc _ hw.second (fun o => continuous_snd.comp (W o).continuous)
  refine ⟨N,L,?_,?_,?_⟩
  · simp only [Data.factorRow,fixedMomentFactor,Data.factorRho,independent,mul_zero]
    exact hn
  · simp only [Data.factorRow,fixedMomentFactor,Data.factorRho,independent,zero_pow
      (by decide : (2:ℕ) ≠ 0),sub_zero,sqrt_one,mul_one]
    exact hl
  filter_upwards [h₀,he] with o h0 h t
  erw [h0 t,zero_add]
  exact (h t).2.trans (add_right_comm ..)

end FactorDrivers


end
end LSV.Calibration.V5
