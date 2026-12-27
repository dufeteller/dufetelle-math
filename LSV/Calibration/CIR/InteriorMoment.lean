/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.UniformCost
import LSV.Calibration.CIR.InteriorJensen

/-!
# Common moments controlling the density, its score and the price flux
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}


theorem xClip_int (H : Interior D c d) (hn : N ≠ 0) (h : Budget U.law (U.toll N) K) :
    Integrable (U.xClip c d) :=
  U.clip_int H U.F.q.score_measurable (U.toll_int hn h U.F.q.score_measurable
    fun z => (U.toll_bounds N z).2.1)

theorem jClip_int (H : Interior D c d) (hn : N ≠ 0) (h : Budget U.law (U.toll N) K) :
    Integrable (U.jClip c d) :=
  U.clip_int H (U.J_meas.div_const 2) (U.toll_int hn h (U.J_meas.div_const 2)
    fun z => (U.toll_bounds N z).2.2)
end Quadratic.Construction
end
end LSV.Calibration.CIR
