/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Projection

/-!
# Joint continuity of the optimizer at positive temperatures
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

open LSV.Interval (corrected)
variable {X Ω : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (Q : X → ProbabilityMeasure ℝ) (Z : X → Ω → ℝ)
  {t : X → Ioi (0:ℝ)} (ht : Continuous t)
  (hm : ∀ s, Measurable (Z s)) (hc : ∀ w, Continuous (fun s => Z s w))
  (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))

include ht hm hc hQ

theorem moving_raw (v : ι → ℝ) : Continuous (fun s => A.raw (Q s) (t s) v) := by
  apply continuous_pi
  intro i
  let f := A.mean (boundedTest (A.test i))
  have hf (s : X) : Continuous (fun x => f (t s,v,x)) :=
    (A.feature_continuous i).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have he (s : X) : A.raw (Q s) (t s) v i = ∫ w, f (t s,v,Z s w) ∂ν := by
    rw [raw,← hQ,integral_map (hm s).aemeasurable (hf s).aestronglyMeasurable]
  simp_rw [he]
  exact continuous_of_dominated (F := fun s w => f (t s,v,Z s w))
    (bound := fun _ => A.B i)
    (fun s => ((hf s).measurable.comp (hm s)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => A.mean_bound ..) (integrable_const _)
    (ae_of_all _ fun w => (A.feature_continuous i).comp
      (ht.prodMk (continuous_const.prodMk (hc w))))

theorem moving_optimizer {ε : ℝ} (hε : 0 < ε) {m : X → ι → ℝ} (hd : Continuous m) :
    Continuous (fun s => A.optimizer (Q s) (t s) (m s) hε) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let v := A.optimizer (Q u) (t u) (m u) hε
  let r (s : X) := corrected (A.raw (Q s) (t s)) ε v
  let C := Real.sqrt (Fintype.card ι : ℝ) / ε
  have hr : Continuous r := (A.moving_raw ν Q Z ht hm hc hQ v).add (continuous_const (y := ε • v))
  have he : r u = m u := A.corrected_eq ..
  have hl : Tendsto (fun s => C * ‖m s - r s‖) (𝓝 u) (𝓝 0) := by
    simpa only [Pi.sub_apply,he,sub_self,norm_zero,mul_zero] using
      (((hd.sub hr).norm).tendsto u).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) hl
  have hb := (A.monotone (Q s) (t s)).inverse_bound hε (A.optimizer (Q s) (t s) (m s) hε) v
  rwa [A.corrected_eq] at hb

end Stage

end
end LSV.Calibration.CIR
