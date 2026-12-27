/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionSet

/-!
# The averaged weak price equation before identification of the nonlinear term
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

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}


variable {u : ℝ → ℝ}

def trace (u f : ℝ → ℝ) (t : ℝ) :=
  ∫ w, u w.1*f w.2 ∂(L.law t : Measure (ℝ × ℝ))

theorem trace_limit (hu : Tensor.Regular u) (hf : Tensor.Regular f) (ht : t ∈ Icc 0 D.T) :
    Tendsto (fun n => (F (L.σ n)).trace u f t) atTop (𝓝 (L.trace u f t)) := by
  let k := ofCompactSupport u hu.1.continuous hu.2
  let h := ofCompactSupport f hf.1.continuous hf.2
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (L.narrow t ht) (product k h)

theorem equation_forty (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hu : Tensor.Regular u) (hf : Tensor.Regular f) (ht : t ∈ Icc 0 D.T) :
    L.trace u f t - L.trace u f 0 =
      ∫ z in Step.slab t, L.projected u f z ∂base D P μ := by
  have hh := (L.trace_limit hu hf ht).sub (L.trace_limit hu hf ⟨le_rfl,D.pos.le⟩)
  exact tendsto_nhds_unique (hh.congr fun n => (F (L.σ n)).equation_forty hu hf ht)
    ((L.tested_projection hi hu hf).integral _ (measurable_fst measurableSet_Ioc))

theorem difference (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hu : Tensor.Regular u) (hf : Tensor.Regular f) (ht : t ∈ Icc 0 D.T) (n : ℕ) :
    ((F (L.σ n)).trace u f t - L.trace u f t) -
    ((F (L.σ n)).trace u f 0 - L.trace u f 0) =
      ∫ z in Step.slab t, FirstMoment.Projection.column D P u f z (L.observation n z) -
        L.projected u f z ∂base D P μ := by
  have hh := L.tested_projection hi hu hf
  rw [integral_sub (hh.seq n).integrableOn hh.limit.integrableOn,
    ← L.equation_forty hi hu hf ht]
  have he := (F (L.σ n)).equation_forty hu hf ht
  unfold observation
  rw [← he]
  ring

end Young

end FirstMoment

end
end LSV.Calibration.CIR
