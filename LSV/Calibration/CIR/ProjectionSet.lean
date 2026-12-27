/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionWeights

/-!
# Convergence on every Borel part of the price occupation base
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


abbrev Field := ℝ × ℝ → ℝ

structure Tested (β : Measure (ℝ × ℝ)) (h : ℕ → Field) (v : Field) : Prop where
  seq : ∀ n, Integrable (h n) β
  limit : Integrable v β
  integral : ∀ E, MeasurableSet E →
    Tendsto (fun n => ∫ z in E, h n z ∂β) atTop (𝓝 (∫ z in E, v z ∂β))

theorem Tested.add {β : Measure (ℝ × ℝ)} {h k : ℕ → Field} {v u : Field}
    (hh : Tested β h v) (hk : Tested β k u) :
    Tested β (fun n z => h n z + k n z) (fun z => v z + u z) where
  seq n := (hh.seq n).fun_add (hk.seq n)
  limit := hh.limit.fun_add hk.limit
  integral E hE := by
    rw [integral_add hh.limit.integrableOn hk.limit.integrableOn]
    exact ((hh.integral E hE).add (hk.integral E hE)).congr fun n =>
      (integral_add (hh.seq n).integrableOn (hk.seq n).integrableOn).symm

theorem tested (hg : L.Weak g) (mg : Measurable g) (bg : ∀ a, ‖g a‖ ≤ C)
    (hw : Integrable w (base D P μ)) :
    Tested (base D P μ) (fun n z => w z*g (L.observation n z))
      (fun z => w z*L.average g z) where
  seq n := hw.mul_bdd (mg.comp (F (L.σ n)).sample_meas).aestronglyMeasurable
    (ae_of_all _ fun z => bg _)
  limit := hw.mul_bdd (L.average_meas mg).aestronglyMeasurable
    (ae_of_all _ (L.average_bound bg))
  integral E hE := by
    have hh := hg _ (hw.indicator hE)
    have he (v : Field) : (∫ z, E.indicator w z*v z ∂base D P μ) =
        ∫ z in E, w z*v z ∂base D P μ := by
      rw [← integral_indicator hE]
      exact integral_congr_ae (ae_of_all _ fun z => (indicator_mul_left E w v).symm)
    rw [← he (L.average g)]
    exact hh.congr fun n => he (fun z => g (L.observation n z))

open FirstMoment.Projection (wu wv wb reaction reaction_regular wu_int wv_int wb_int
  mixed_meas mixed_bound)

def projected (u f : ℝ → ℝ) (z : ℝ × ℝ) :=
  wu u z * L.average (R (reaction P f)) z + wv D u z * L.average (S f) z +
    wb D P u z * L.average (mixed (deriv f)) z

theorem tested_projection (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {u : ℝ → ℝ} (hu : Tensor.Regular u) (hf : Tensor.Regular f) :
    Tested (base D P μ)
      (fun n z => FirstMoment.Projection.column D P u f z (L.observation n z))
      (L.projected u f) := by
  have hr := reaction_regular P hf
  obtain ⟨A,hA⟩ := hr.bound
  obtain ⟨B,hB⟩ := hf.bound
  obtain ⟨C,hC⟩ := mixed_bound hf.slope
  have h₁ := L.tested (L.weak_R hr.1.continuous hr.2) (R_meas hr.1.continuous.measurable)
    (R_bound hA) (wu_int hu)
  have h₂ := L.tested (L.weak_S hi hf.1.continuous hf.2) (S_meas hf.1.continuous.measurable)
    (S_bound hB) (wv_int hu)
  have h₃ := L.tested (L.weak_mixed hi hf.slope) (mixed_meas hf.slope.1.continuous.measurable)
    hC (wb_int hu)
  have he (n : ℕ) (z : ℝ × ℝ) := FirstMoment.Projection.column_eq D P u f z
    (L.observation n z) ((F _).admissible z)
  simp_rw [he]
  exact (h₁.add h₂).add h₃

end Young

end FirstMoment

end
end LSV.Calibration.CIR
