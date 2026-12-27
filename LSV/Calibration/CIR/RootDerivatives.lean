/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RankCurrent
import LSV.Calibration.CIR.RootFields
import LSV.Calibration.CIR.InteriorProbe

/-!
# Identification of both classical derivatives before passing to the limit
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


theorem price_root (n : ℕ) (t : D.Time) (x y : ℝ) (hy : 0 < y) :
    Axis.price.root P F.q.q (F.density n) ((t,x),y) =
      ((F.A n).horizontal (D.temp F.m t) (F.dual n t)).root x y := by
  let w := F.input n t x
  let S := (F.A n).slice w
  have hp := F.q.positive _ t.2 x
  change √(Physical.tilted (F.density n) ((t,x),y) / (F.q.q (t,x)*1)) = √(y*S.u y/S.M)
  rw [F.tilted_fibre,F.density_eq n t.2 _ hy,mul_one]
  change √(y*(F.q.q (t,x)*S.u y)/S.M/F.q.q (t,x)) = _
  rw [div_right_comm,mul_left_comm,mul_div_cancel_left₀ _ hp.ne']

theorem factor_root (n : ℕ) (t : D.Time) (x y : ℝ) (hy : 0 < y) :
    Axis.factor.root P F.q.q (F.density n) ((t,x),y) =
      (F.A n).verticalRoot (F.input n t x) y := by
  change √(F.density n ((t,x),y)/(F.q.q (t,x)*y^(P.ν-1))) = _
  rw [F.density_eq n t.2 _ hy,mul_div_mul_left _ _ (F.q.positive _ t.2 _).ne']
  rfl

theorem root_derivatives (n : ℕ) (i : Axis) :
    i.Derivative D (i.root P F.q.q (F.density n)) (F.gradient n i) := by
  intro t x y hy
  cases i
  · simp only [F.price_root n t _ _ hy,F.gradient_eq]
    exact ((F.A n).horizontal (D.temp F.m t) (F.dual n t)).root_diff x hy
  · simp only [F.gradient_eq]
    refine ((F.A n).verticalRoot_deriv (F.input n t x) F.B hy).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with z hz
    exact F.factor_root n t x z hz

end Sequence

end
end LSV.Calibration.CIR
