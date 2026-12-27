/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungField

/-!
# The calibrated graphs over the normalized price occupation measure
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)


open Rigidity (Admissible State)

theorem occupation_total (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (hQ : Continuous Q) :
    Fisher.occupation T Q hQ univ = ENNReal.ofReal T := by
  unfold Fisher.occupation
  rw [Measure.compProd_apply_univ]
  unfold Fisher.times
  rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]

def weight (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) :
    ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(ENNReal.ofReal D.T)⁻¹ • base D P μ,by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    have hb : base D P μ univ = ENNReal.ofReal D.T := occupation_total D.T
      ((D.target P).prices μ) (Classical.choose_spec ((D.target P).coupling μ)).1
    rw [hb]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr D.pos).ne' ENNReal.ofReal_ne_top⟩

theorem recover :
    ENNReal.ofReal D.T • (weight D P μ : Measure (ℝ × ℝ)) = base D P μ := by
  change _ • ((ENNReal.ofReal D.T)⁻¹ • base D P μ) = _
  rw [smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr D.pos).ne'
    ENNReal.ofReal_ne_top,one_smul]

def sampleOf (z : State) (hz : Admissible z) : Sample :=
  ⟨z,by
    intro R hr
    refine le_trans ?_ hz.2.2.symm.le
    refine integral_mono_ae ((boundedSize R hr).integrable (z.1 : Measure ℝ)) hz.2.1 ?_
    filter_upwards [hz.1] with y hy
    exact (min_le_left |y| R).trans_eq (abs_of_pos hy)⟩

namespace Step
variable (V : Step D P μ n)

def sample (z : ℝ × ℝ) : Sample :=
  sampleOf (V.exists_field.choose z) (V.exists_field.choose_spec.2.1 z)

theorem sample_meas : Measurable V.sample :=
  Sample.lift_measurable V.exists_field.choose_spec.1

theorem admissible (z) : Admissible (V.sample z).state := V.exists_field.choose_spec.2.1 z

theorem graph_ae : ∀ᵐ z ∂base D P μ,
    (V.sample z).law.toMeasure = V.sectionLaw z ∧ (V.sample z).mean = V.M z :=
  V.exists_field.choose_spec.2.2

abbrev pair (z : ℝ × ℝ) := (z,V.sample z)

theorem pair_meas : Measurable V.pair := measurable_id.prodMk V.sample_meas

def graph := (weight D P μ).map V.pair

theorem graph_map : (V.graph : Measure ((ℝ × ℝ) × Sample)) =
    (weight D P μ : Measure (ℝ × ℝ)).map V.pair := ProbabilityMeasure.toMeasure_map ..

theorem graph_eq :
    ENNReal.ofReal D.T • (V.graph : Measure ((ℝ × ℝ) × Sample)) =
      (base D P μ).map V.pair := by
  rw [V.graph_map,← Measure.map_smul _ V.pair_meas.aemeasurable,recover]

theorem graph_price : V.graph.map Prod.fst = weight D P μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,V.graph_map,Measure.map_map measurable_fst V.pair_meas]
  exact Measure.map_id

end Step

end FirstMoment

end
end LSV.Calibration.CIR
