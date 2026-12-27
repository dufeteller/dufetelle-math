/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainExistence

/-!
# Monotonicity of the admissible powers and eventual validity of Proposition 3
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le loss loss_ge)
namespace Gain
variable {ν s p : ℝ} {m n j : ℕ}


theorem Choice.increase (R : Choice ν s m) (h : m ≤ n) : Nonempty (Choice ν s n) := by
  have hh : (m:ℝ) ≤ n := by exact_mod_cast h
  have hm := two_pos.trans R.large
  have hν := R.positive
  refine ⟨R.positive,R.regular,R.large.trans_le hh,R.horizon.trans_le hh,R.b,?_,?_⟩
  · apply lt_of_le_of_lt _ R.price
    have ho : 0 < order ν := one_pos.trans_le (le_max_left ..)
    unfold beta
    gcongr
  apply lt_of_lt_of_le R.factor
  unfold eta delta
  gcongr

theorem eventually_admissible (hν : 0 < ν) (hs : s ∈ Ioo (1/(2+ν)) 1) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Choice ν s n) := by
  obtain ⟨m,⟨R⟩⟩ := choose hν hs
  exact (eventually_ge_atTop m).mono fun _ hn => R.increase hn

end Gain


end
end LSV.Calibration.CIR
