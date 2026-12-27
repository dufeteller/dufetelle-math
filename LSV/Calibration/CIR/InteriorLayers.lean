/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorPair

/-!
# Layer data under the weak scalar equation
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

open LogApprox (clock)

variable (A : Gate.Room D.T j c d) {ε : ℝ} {Q : Field}

variable {w : ℝ} (s : Dynamic.Tuning p w (decay P)) {B H : ℝ}


def LocalResolutions (B : ℝ) :=
  ∀ n i j, ∀ l ∈ Ioc (0:ℝ) 1, ∃ Q b e : Field,
    U.Decomposition s B l j Q b e ∧ U.Accurate n i l j Q

theorem weak_layers (hw : Integrable U.burden U.law)
    (h : U.InverseMoment p K) (hk : endpointCost P D.T m+3 ≤ B)
    (hB : 0 < B) (hL : ∀ n i, U.Local n i s B)
    (hr : U.LocalResolutions s B) :
    Nonempty (s.LayerData U.law B U.N U.singular (U.inverseCost p)) := by
  refine ⟨bins P,U.part,U.double_telescope s.gt_one.le h,?_⟩
  intro n i _
  have E := hL n i
  refine ⟨_,_,_,_,_,E,?_⟩
  intro l hl
  obtain ⟨j,hj⟩ := U.truncation n i hw hl.1
  obtain ⟨Q,b,e,hd,hu⟩ := hr n i j l hl
  have hs := hd.split
  have h₁ : AEStronglyMeasurable (fun z => trim D.T j (time b) z*U.jump n i z) U.law :=
    ((trim_meas D.T j (LogApprox.meas_part b (1,0))).mul (U.jump_meas n i)).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (fun z => trim D.T j (price e) z*U.flowDelta n i z) U.law :=
    ((trim_meas D.T j (LogApprox.meas_part e (0,1))).mul (U.flowDelta_meas n i)).aestronglyMeasurable
  have h₃ : AEStronglyMeasurable (fun z => trim D.T j e z*U.sourceDelta n i z) U.law :=
    ((trim_meas D.T j hd.smooth.continuous.measurable).mul (U.sourceDelta_meas n i)).aestronglyMeasurable
  have hn := zero_lt_one.trans_le U.one_le
  have hr' := radius_pos n
  have hi := inv_pos.mpr (radius_pos i)
  have hk' : 0 < B := hB
  have hl' := zero_lt_one.trans_le (Λ_one n)
  have hp := hl.1
  have ha := (s.pairing hn hr' hi (by positivity : 0 < l^(-1-s.η))
    (by positivity : 0 ≤ B*Λ n*√(radius n)) E.energy E.boundary E.moment
    hs.time E.density h₁).1
  have hc := (s.pairing hn hr' hi one_pos
    (by positivity : 0 ≤ B*Λ n*((radius i)⁻¹)^w) E.energy E.boundary E.moment
    hs.price E.flux h₂).1
  exact ⟨_,_,_,hs,U.local_transfer n i s hw hp hk hd hj hu ha hc,h₁,h₂,h₃⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
