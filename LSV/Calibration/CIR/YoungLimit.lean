/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungTight
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Joint extraction of time marginals and the limit in (38)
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

variable (F : ∀ n, Step D P μ n)


open ProbabilityTheory

instance : Nonempty Sample := by
  let a : Rigidity.State := (⟨Measure.dirac 1,by infer_instance⟩,1)
  have ha : Rigidity.Admissible a := by
    change Rigidity.Lives (Measure.dirac 1) ∧ Integrable id (Measure.dirac (1:ℝ)) ∧
      (1:ℝ) = ∫ y, y ∂Measure.dirac 1
    simp [Rigidity.Lives,integrable_dirac]
  exact ⟨sampleOf a ha⟩

structure Young extends Narrow F where
  joint : ProbabilityMeasure ((ℝ × ℝ) × Sample)
  limit : Tendsto (fun n => (F (σ n)).graph) atTop (𝓝 joint)

theorem young_limit (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) : Nonempty (Young F) := by
  obtain ⟨L⟩ := extract F hy hi
  have hc := isCompact_closure_of_isTightMeasureSet (S := range (fun n => (F n).graph))
    (graph_tight F hy hi)
  obtain ⟨J,_,τ,hτ,ht⟩ := hc.tendsto_subseq (x := fun n => (F (L.σ n)).graph)
    (fun n => subset_closure ⟨L.σ n,rfl⟩)
  exact ⟨⟨⟨L.σ ∘ τ,L.strict.comp hτ,L.law,L.continuous,L.start,L.lives,
    fun _ hu => (L.narrow _ hu).comp hτ.tendsto_atTop⟩,J,ht⟩⟩

namespace Young
variable {F} (L : Young F)

theorem price_marginal : L.joint.toMeasure.fst = (weight D P μ : Measure (ℝ × ℝ)) := by
  have hc := ProbabilityMeasure.continuous_map
    (f := @Prod.fst (ℝ × ℝ) Sample) continuous_fst
  have hh := hc.continuousAt.tendsto.comp L.limit
  simp only [Function.comp_def,Step.graph_price] at hh
  have he := tendsto_nhds_unique hh tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure he

abbrev Y := L.joint.toMeasure.condKernel

abbrev mix := base D P μ ⊗ₘ L.Y

theorem disintegrate :
    L.mix = ENNReal.ofReal D.T • L.joint.toMeasure := by
  unfold mix
  rw [← recover,Measure.compProd_smul_left,← L.price_marginal,
    L.joint.toMeasure.disintegrate L.Y]

theorem equation_thirty_eight (f : BoundedContinuousFunction ((ℝ × ℝ) × Sample) ℝ) :
    Tendsto (fun n => ∫ z, f ((F (L.σ n)).pair z) ∂base D P μ)
      atTop (𝓝 (∫ p, f p ∂L.mix)) := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp L.limit f
  rw [L.disintegrate,integral_smul_measure]
  refine (hh.const_smul _).congr (fun n => ?_)
  rw [← integral_smul_measure,Step.graph_eq,integral_map
    (F _).pair_meas.aemeasurable f.continuous.aestronglyMeasurable]

end Young

end FirstMoment

end
end LSV.Calibration.CIR
