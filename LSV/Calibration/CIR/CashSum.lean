/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceRows
import LSV.StrongExistence.SmallerStopIntegral

/-!
# Adding both local price integrals on a common sequence of stops
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (Cylinder Point pathHorizon)
open OriginalLSVCoefficientValues
variable {D : Market} {P : Parameters}


theorem local_sum {d : OriginalLSVCoefficientValues} (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {A B : Icc (0:ℝ) d.T → Ω → ℝ} {a b : ℝ → Ω → ℝ}
    {J K : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ A a J)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B b K) :
    Locally (fun Y => Martingale Y ℱ μ) ℱ (fun t o => J o t + K o t) μ := by
  obtain ⟨σ,hσ,hm,he,hi⟩ := hJ
  obtain ⟨ρ,hρ,hn,hf,hk⟩ := hK
  let τ (n : ℕ) (o : Ω) := min (σ n o) (ρ n o)
  have ht (n : ℕ) : IsStoppingTime ℱ (fun o => (τ n o : WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [τ,WithTop.coe_min] using (hσ n).min (hρ n)
  refine d.locally_martingale_of_compact_stops hT.le μ ℱ _ ?_ τ ht ?_ ?_ ?_
  · filter_upwards [hi.initial_zero,hk.initial_zero] with o hj ho
    exact (congrArg₂ (· + ·) hj ho).trans (zero_add _)
  · filter_upwards [hm,hn] with o ho hp
    exact ho.min hp
  · filter_upwards [he,hf] with o ⟨n,h1⟩ ⟨m,h2⟩
    refine ⟨max n m,fun k h => ?_⟩
    change min (σ k o).val (ρ k o).val = _
    rw [h1 k ((le_max_left ..).trans h),h2 k ((le_max_right ..).trans h),min_self]
  intro n
  exact (hi.martingale_at_smaller_stop (hT := hT) n (ht n) (fun _ => min_le_left _ _)).add
    (hk.martingale_at_smaller_stop (hT := hT) n (ht n) (fun _ => min_le_right _ _))

end
end LSV.Calibration.CIR
