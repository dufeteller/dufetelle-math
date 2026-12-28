/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeOperators
import DufetelleMath.MathematicalFinance.TangentHigherSobolevCurrents

/-! The spatial operators in the nonlinear source and the strong tangent currents
use the same divergence, with the sign appropriate to the negative generator. -/

namespace DufetelleMath.MathematicalFinance

local notation "H" => periodicSobolevHn 1 1

set_option maxHeartbeats 1500000 in
/-- The order restriction commutes with the first price derivative. -/
theorem periodicSobolevHnDx_restrict (s : ℕ) (u : H (s + 2)) :
    periodicSobolevHnDx 1 1 s (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) u) =
      periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (periodicSobolevHnDx 1 1 (s+1) u) := by
  let X := periodicSobolevHnDx 1 1 s
  let DX := periodicSobolevHnDx 1 1 (s+1)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  let RT := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  have h : (fun v => X (RT v)) = fun v => R (DX v) := by
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).equalizer
      (X.continuous.comp RT.continuous) (R.continuous.comp DX.continuous) ?_
    funext v
    simp only [Function.comp_apply, X, DX, R, RT, periodicSobolevHnRestrict_on_smooth,
      periodicSobolevHnDx_on_smooth]
  exact congrFun h u

set_option maxHeartbeats 1500000 in
/-- The order restriction commutes with the first factor derivative. -/
theorem periodicSobolevHnDy_restrict (s : ℕ) (u : H (s + 2)) :
    periodicSobolevHnDy 1 1 s (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) u) =
      periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (periodicSobolevHnDy 1 1 (s+1) u) := by
  let Y := periodicSobolevHnDy 1 1 s
  let DY := periodicSobolevHnDy 1 1 (s+1)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  let RT := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  have h : (fun v => Y (RT v)) = fun v => R (DY v) := by
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).equalizer
      (Y.continuous.comp RT.continuous) (R.continuous.comp DY.continuous) ?_
    funext v
    simp only [Function.comp_apply, Y, DY, R, RT, periodicSobolevHnRestrict_on_smooth,
      periodicSobolevHnDy_on_smooth]
  exact congrFun h u

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The negative divergence of the two tangent currents is the negative of
the four source terms, with the two distinct density corrections. -/
theorem tangentHigherSpatialOperatorFromMultipliers_source (s : ℕ)
    (M : Fin 6 → H (s+2) →L[ℝ] H (s+2)) (u : H (s+2)) :
    let k := M 1 (periodicHigherFibreProjection (s+2) (M 2 u))
    let D := periodicSobolevTimeSourceOperators s
    tangentHigherSpatialOperatorFromMultipliers s M u =
      -(D 0 (M 0 (u-k)) + D 1 (M 3 (u-(1/2 : ℝ) • k)) + D 2 (M 4 u) - D 3 (M 5 u)) := by
  let k := M 1 (periodicHigherFibreProjection (s+2) (M 2 u))
  let v := M 0 (u-k)
  let w := M 3 (u-(1/2 : ℝ) • k)
  let Dx := periodicSobolevHnDx 1 1 s
  let Dy := periodicSobolevHnDy 1 1 s
  let DX := periodicSobolevHnDx 1 1 (s+1)
  let DY := periodicSobolevHnDy 1 1 (s+1)
  let RT := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  change -(Dx ((1/2 : ℝ) • (DX v + RT v) + DY w) +
      Dy ((1/2 : ℝ) • DY (M 4 u) - RT (M 5 u))) =
    -((1/2 : ℝ) • (Dx (DX v) + R (DX v)) + Dx (DY w) +
      (1/2 : ℝ) • Dy (DY (M 4 u)) - R (DY (M 5 u)))
  rw [map_add, map_smul, map_add, map_sub, map_smul]
  rw [show Dx (RT v) = R (DX v) from periodicSobolevHnDx_restrict s v,
    show Dy (RT (M 5 u)) = R (DY (M 5 u)) from periodicSobolevHnDy_restrict s (M 5 u)]
  abel

end DufetelleMath.MathematicalFinance
