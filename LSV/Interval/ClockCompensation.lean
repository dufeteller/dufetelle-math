/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ClockPaths
import LSV.Interval.CoefficientClock
import LSV.PlanarPathCoefficientIntegral

/-!
# Substitution along each continuous sample path

The clamping convention outside the time interval is compatible
with monotone changes of time. This also takes care of both endpoints.
-/

open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Interval.Clock
noncomputable section

variable (c : Clock) {T : ℝ} (hT : 0 < T)

theorem forward_clamp (s : ℝ) :
    c.forward T (scalarTimeClamp T hT.le (c.change.symm s)) =
      scalarTimeClamp (c.change T) (c.change_pos hT).le s := by
  apply Subtype.ext
  change c.change (max 0 (min T (c.change.symm s))) = max 0 (min (c.change T) s)
  rw [c.change.monotone.map_max,c.change.monotone.map_min,c.change_zero,c.change.apply_symm_apply]

theorem path_integral (g : Point → ℝ) (t : Icc (0:ℝ) T) (z : Paths (c.change T)) :
    planarPathCoefficientIntegral (c.field g) (c.change T) (c.change_pos hT).le
        (c.forward T t) z =
      planarPathCoefficientIntegral g T hT.le t (c.pull T z) := by
  unfold planarPathCoefficientIntegral
  rw [← c.interval_integral t.val (fun r => g (r,c.pull T z (scalarTimeClamp T hT.le r)))]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [field,rate,pull,ContinuousMap.comp_apply,c.forward_clamp hT]

end
end LSV.Interval.Clock
