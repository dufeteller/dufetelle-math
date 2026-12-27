/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorWork

/-!
# Second factor integration by parts without a singular square of the weight derivative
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

variable (w : Inputs ι) (B : Barrier A.P A.U)

open Mode.Growth (const weight)

def correction (y : ℝ) :=
  (A.P.ν*A.U.mode.first y + y*A.U.mode.second y)*(A.logRatio w y - 1)

variable (hp : B.Polynomial)
include hp

theorem correction_growth : A.U.mode.Growth (A.correction w) :=
  (((const _).mul A.U.mode.first_growth).add (Mode.Growth.id.mul A.U.mode.second_growth)).mul
    ((A.logRatio_growth w B hp).sub (const _))

theorem correction_identity :
    A.avg w (fun y => y*A.g w B y*A.testY w B y) =
      A.I w B - A.avg w (A.correction w) := by
  let f y := A.U.mode.first y*(A.logRatio w y-1)
  let k y := A.U.mode.second y*(A.logRatio w y-1) + A.U.mode.first y*A.g w B y
  have hh := (A.logRatio_growth w B hp).sub (const 1)
  have hf : A.U.mode.Growth f := A.U.mode.first_growth.mul hh
  have hk : A.U.mode.Growth k := (A.U.mode.second_growth.mul hh).add
    (A.U.mode.first_growth.mul (A.g_growth w B hp))
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt f (k y) y :=
    (A.U.mode.derivative₂ hy).mul ((A.logRatio_dy w B hy).sub_const _)
  have hg := (Mode.Growth.id.mul (A.g_growth w B hp)).mul (A.testY_growth w B hp)
  have hi := A.fisher_growth w B hp
  have hc := A.correction_growth w B hp
  have he : A.avg w (fun y => y*A.g w B y*A.testY w B y - A.fisher w B y +
      A.correction w y) = 0 := by
    refine Eq.trans (A.avg_congr w ?_) (A.vertical_parts w B hp hf hk hd)
    intro y hy
    rw [A.testY_eq w B hy]
    unfold f k correction fisher
    ring
  rw [A.avg_add w (hg.sub hi) hc,A.avg_sub w hg hi] at he
  unfold I
  linarith

theorem factor_formula :
    A.factorWork w B = -(A.P.σ^2/2)*A.I w B +
      A.P.σ^2/2*A.avg w (A.correction w) +
      A.P.κ*(A.P.ν*(A.slice w).L + A.avg w (fun y => y*A.U.mode.first y)) -
      A.P.κ*A.avg w (fun y => y*A.U.mode.first y*A.logRatio w y) := by
  have hi := (Mode.Growth.id.mul weight).mul (A.g_growth w B hp)
  have hj := (Mode.Growth.id.mul A.U.mode.first_growth).mul (A.logRatio_growth w B hp)
  have he : A.avg w (fun y => y*A.testY w B y) =
      A.avg w (fun y => y*A.U.mode.w y*A.g w B y + y*A.U.mode.first y*A.logRatio w y) :=
    A.avg_congr w fun y hy => by rw [A.testY_eq w B hy]; ring
  rw [A.factor_parts w B hp,A.correction_identity w B hp,he,A.avg_add w hi hj,
    A.weight_score w B hp]
  ring

end Stage

end
end LSV.Calibration.CIR
