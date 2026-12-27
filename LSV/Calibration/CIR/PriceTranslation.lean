/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceGap
import LSV.Calibration.CIR.CommonLimit

/-!
# Uniform price translation of the approximations, integrated over all prices and factors
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


theorem price_gap_small {τ ε : ℝ} (hτ : τ ∈ Ioc 0 D.T) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n : ℕ, (∫ t in Icc τ D.T, F.gap n (d,0) t) < ε := by
  obtain ⟨R,hr,hR⟩ := (((F.loss_large hτ).eventually (gt_mem_nhds (half_pos he))).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [(F.loss_small hτ hR).eventually (gt_mem_nhds hr),
    F.price_shift_small hτ hR (show 0 < ε/2/R by positivity)] with d hl hw n
  obtain ⟨hi,hb⟩ := hw n
  have hj := F.loss_integrable hτ hR d
  refine (integral_mono_ae (F.gap_integrable n (d,0) hτ) (hj.fun_add (hi.const_mul R))
    ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact F.price_gap hR n d ⟨t,hτ.1.trans_le ht.1,ht.2⟩
  rw [integral_add hj (hi.const_mul R),integral_const_mul]
  exact (add_lt_add hl ((lt_div_iff₀' hR).mp hb)).trans_eq (add_halves _)

end Sequence

end
end LSV.Calibration.CIR
