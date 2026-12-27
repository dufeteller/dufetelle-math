/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedTest

/-!
# The coefficients and spatial derivatives in (68), evaluated on a frozen vector
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)

variable (v : ℕ → ℝ)

variable (a : ℕ)


def weightedDir (a j : ℕ) := ((U.logTest a).sub (U.logTest j)).timesExp (v j)

def weightedCut :=
  (U.windowArg R n i).clipSlope.mul ((U.weightedDir v a i).sub (U.weightedDir v a n))

def weightedPartial (n a : ℕ) : ℕ → Truncated.Test
  | 0 => (U.weightedDir v a (n+1)).sub (U.weightedDir v a n)
  | i+1 => ((weightedPartial n a i).mul (U.windowTest R n (n+i+1))).plus
      ((U.kept R n i).mul (U.weightedCut R n (n+i+1) v a))

def diffMass :=
  ((Truncated.Test.constant (v (n+i))).mul (U.kept R n i)).plus (U.weightedPartial R v n (n+i) i)

def diffIncrement :=
  (U.diffMass R n (i+1) v).sub (if i = 0 then Truncated.Test.constant 0 else U.diffMass R n i v)

theorem weightedDir_good (hw : Integrable U.burden U.law) :
    (U.weightedDir v a i).Good D.T :=
  ((U.logTest_good a hw).sub (U.logTest_good i hw)).timesExp _

theorem weightedCut_good (hw : Integrable U.burden U.law) :
    (U.weightedCut R n i v a).Good D.T :=
  (((U.logTest_good i hw).sub (U.logTest_good n hw)).sub
    (Truncated.Test.good_const (log R.height-log (radius i^R.α)))).clipSlope.mul
      ((U.weightedDir_good i v a hw).sub (U.weightedDir_good n v a hw))

theorem weightedPartial_good (hw : Integrable U.burden U.law) :
    (U.weightedPartial R v n a i).Good D.T := by
  induction i with
  | zero => exact (U.weightedDir_good (n+1) v a hw).sub (U.weightedDir_good n v a hw)
  | succ i ih =>
    rw [weightedPartial]
    exact (ih.mul ((((U.logTest_good (n+i+1) hw).sub (U.logTest_good n hw)).sub
      (Truncated.Test.good_const (log R.height-log (radius (n+i+1)^R.α)))).apply clip_smooth)).plus
      ((U.kept_good R n i hw).mul (U.weightedCut_good R n _ v a hw))

theorem diffMass_good (hw : Integrable U.burden U.law) :
    (U.diffMass R n i v).Good D.T :=
  ((Truncated.Test.good_const _).mul (U.kept_good R n i hw)).plus (U.weightedPartial_good R n i v _ hw)

theorem diffIncrement_good (hw : Integrable U.burden U.law) :
    (U.diffIncrement R n i v).Good D.T := by
  apply (U.diffMass_good R n (i+1) v hw).sub
  split
  · exact Truncated.Test.good_const _
  exact U.diffMass_good R n i v hw

theorem weightedDir_value (hz : U.Values z) :
    (U.weightedDir v a i).value z = v i*(U.layer a z/U.layer i z) := by
  simp only [weightedDir,Truncated.Test.timesExp_value,Truncated.Test.sub,U.logTest_difference i a hz,
    exp_log (div_pos (U.layer_bounds _ hz).1.1 (U.layer_bounds _ hz).1.1)]

theorem weightedDir_dx :
    (U.weightedDir v a i).dx z = (U.weightedDir v a i).value z * (U.response a z-U.response i z) :=
  Truncated.Test.timesExp_dx _ _ _
end Quadratic.Construction
end
end LSV.Calibration.CIR
