/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstApproximation
import LSV.Calibration.CIR.RigidityState

/-!
# A closed space of conditional laws with a separate moment coordinate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Rigidity (State Admissible)


def boundedSize (R : ℝ) (hr : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  .mkOfBound ⟨fun y => min |y| R,by fun_prop⟩ R (by
    intro x y
    change dist (min |x| R) (min |y| R) ≤ R
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [min_le_right |x| R,min_le_right |y| R,
      le_min (abs_nonneg x) hr,le_min (abs_nonneg y) hr])

def truncated (R : ℝ) (hr : 0 ≤ R) (K : ProbabilityMeasure ℝ) :=
  ∫ y, boundedSize R hr y ∂(K : Measure ℝ)

theorem truncated_continuous (R : ℝ) (hr : 0 ≤ R) : Continuous (truncated R hr) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction _

/-- Closed under narrow limits. Equality of the mean and the first moment
will follow from tail control, not from continuity of the first moment. -/
structure Sample where
  state : State
  bound : ∀ R (hr : 0 ≤ R), truncated R hr state.1 ≤ state.2

namespace Sample

theorem injective : Function.Injective state := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ rfl
  rfl

instance : TopologicalSpace Sample := .induced state inferInstance
instance : MeasurableSpace Sample := borel _
instance : BorelSpace Sample := ⟨rfl⟩

theorem inducing : Topology.IsInducing state := ⟨rfl⟩

theorem closed : IsClosed (range state) := by
  have he : range state =
      ⋂ (R : ℝ) (hr : 0 ≤ R), {z : State | truncated R hr z.1 ≤ z.2} := by
    ext z
    simp only [mem_range,mem_iInter,mem_ofPred_eq]
    exact ⟨by rintro ⟨w,rfl⟩; exact w.bound,fun h => ⟨⟨z,h⟩,rfl⟩⟩
  rw [he]
  exact isClosed_iInter fun R => isClosed_iInter fun hr =>
    isClosed_le ((truncated_continuous R hr).comp continuous_fst) continuous_snd

abbrev law (a : Sample) := a.state.1
abbrev mean (a : Sample) := a.state.2

theorem law_continuous : Continuous law := inducing.continuous.fst
theorem mean_continuous : Continuous mean := inducing.continuous.snd

theorem nonnegative (a : Sample) : 0 ≤ a.mean :=
  (integral_nonneg (μ := (a.law : Measure ℝ)) (f := boundedSize 0 le_rfl)
    (fun y => le_min (abs_nonneg y) le_rfl)).trans (a.bound 0 le_rfl)

theorem tight (M : ℝ) : IsTightMeasureSet
    {μ : Measure ℝ | ∃ K ∈ law '' {a | a.mean ≤ M}, K.toMeasure = μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hp := ENNReal.ofReal_pos.mp hr
  let R := (|M|+1)/r
  have hR : 0 < R := by unfold R; positivity
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro μ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  let K := (a.law : Measure ℝ)
  let f := boundedSize R hR.le
  have hg : 0 ≤ᵐ[K] f := Eventually.of_forall fun y => le_min (abs_nonneg y) hR.le
  have ht := (mul_meas_ge_le_integral_of_nonneg hg (f.integrable K) R).trans
    ((a.bound R hR.le).trans ha)
  have hu : K.real {y | R ≤ f y} ≤ r := by
    refine (mul_le_mul_iff_right₀ hR).mp (ht.trans ?_)
    unfold R
    rw [div_mul_cancel₀ _ hp.ne']
    linarith [le_abs_self M]
  have hs : (Icc (-R) R)ᶜ ⊆ {y | R ≤ f y} := by
    intro y hy
    exact le_min (le_of_not_ge fun h => hy (abs_le.mp h)) le_rfl
  exact (measure_mono hs).trans (le_trans (by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top K _)]
      using ENNReal.ofReal_le_ofReal hu) hr'.le)

theorem sublevel (M : ℝ) : IsCompact {a : Sample | a.mean ≤ M} := by
  have hc := isCompact_closure_of_isTightMeasureSet
    (S := law '' {a | a.mean ≤ M}) (tight M)
  apply (inducing.isCompact_preimage closed
    (hc.prod (isCompact_Icc (a := 0) (b := M)))).of_isClosed_subset
    (isClosed_le mean_continuous continuous_const)
  exact fun a ha => ⟨subset_closure ⟨a,ha,rfl⟩,a.nonnegative,ha⟩

end Sample

end FirstMoment

end
end LSV.Calibration.CIR
