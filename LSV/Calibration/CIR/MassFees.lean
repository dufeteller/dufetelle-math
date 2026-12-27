/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassPairing
import LSV.Calibration.CIR.MassSeries

/-!
# Summability of the directional and source losses over both cutoff indices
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
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)


open Truncated (Mild depth sourcePower)
variable {u T l γ δ J c : ℝ}


theorem direction_mild (P : Parameters) {f : ℕ × ℕ → ℕ} (h : Mild (fun z => (f z:ℝ))) :
    Mild (fun z => directionFee P (f z)) := by
  simp only [directionFee,productFee,Nat.cast_add,Nat.cast_one]
  exact (Mild.const _).add ((Mild.const _).add ((h.add (Mild.const _)).mul (Mild.const _)))

theorem source_mild (R : Orders P.ν b) (u : ℝ) :
    Mild (fun z => sourceFee R u (depth z)) := by
  have hd := direction_mild P (f := depth) Mild.index
  have hs : Mild (fun z => secondFee P (depth z) (depth z)) :=
    (Mild.const _).add (Mild.index.mul ((Mild.const _).mul hd))
  have hj : Mild (fun z => jacobianFee P (depth z)) := hd.add hs
  unfold sourceFee
  exact ((((Mild.const _).mul hd).mul (Mild.const _)).mul (Mild.const _)).add
    ((((Mild.const _).mul hj).mul (Mild.const _)).mul (Mild.const _))

/-- The constants will be summed independently of the selected price smoothing. -/
def rootWeight (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J γ δ c : ℝ) (z : ℕ × ℕ) :=
  changeCharge R T m J * c^(-1-δ) *
    radius (depth z)^(Gain.eta P.ν R.k-γ*(1+δ)) +
  leadCharge P u T m b B H J * radius (depth z)^(decay P * Gain.delta R.k)

def dualWeight (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J : ℝ) (z : ℕ × ℕ) :=
  tailCharge R u T m B H J * directionFee P z.2 *
    radius (depth z)^(Gain.delta R.k-R.α)

def sourceWeight (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H γ : ℝ) (z : ℕ × ℕ) :=
  2*sourceFee R u (depth z)*scalePrice P T m b B H *
    radius (depth z)^(γ+sourcePower R.α)

theorem weight_sums (hγ : (1+R.α)/2 < γ) (hδ : γ*(1+δ) < Gain.eta P.ν R.k) :
    Summable (rootWeight R u T m B H J γ δ c) ∧
    Summable (dualWeight R u T m B H J) ∧ Summable (sourceWeight R u T m B H γ) := by
  refine ⟨?_,?_,?_⟩
  · exact ((Mild.const _) _ (sub_pos.mpr hδ)).add
      ((Mild.const _) _ (mul_pos (decay_pos P) (R.α_pos.trans R.flux)))
  · exact ((Mild.const _).mul (direction_mild P (f := Prod.snd) Mild.snd)) _ (sub_pos.mpr R.flux)
  · exact (((Mild.const _).mul (source_mild R u)).mul (Mild.const _)) _
      (by unfold sourcePower; linarith)

end Quadratic.Construction
end
end LSV.Calibration.CIR
