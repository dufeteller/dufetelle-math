/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedSourceTerms
import LSV.Calibration.CIR.LocalisedMeasurable

/-!
# Source of the homogeneous increment, including the spatial variation of its coefficients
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


open Truncated.Test (fixed frozen Diagonal)

variable (f : ℕ → Field) (a : ℕ)

theorem weightedDir_diag (hf : ∀ j, Measurable (f j)) :
    Diagonal (fun z => U.weightedDir (fun j => f j z) a i) :=
  (frozen (hf i)).mul (fixed _)

theorem weightedCut_diag (hf : ∀ j, Measurable (f j)) :
    Diagonal (fun z => U.weightedCut R n i (fun j => f j z) a) :=
  (fixed _).mul ((U.weightedDir_diag i f a hf).sub (U.weightedDir_diag n f a hf))

theorem weightedPartial_diag (hf : ∀ j, Measurable (f j)) :
    Diagonal (fun z => U.weightedPartial R (fun j => f j z) n a i) := by
  induction i with
  | zero => exact (U.weightedDir_diag _ f a hf).sub (U.weightedDir_diag _ f a hf)
  | succ i ih =>
    exact (ih.mul (fixed _)).plus ((fixed _).mul (U.weightedCut_diag R n _ f a hf))

theorem diffMass_diag (hf : ∀ j, Measurable (f j)) :
    Diagonal (fun z => U.diffMass R n i (fun j => f j z)) :=
  ((frozen (hf _)).mul (fixed _)).plus (U.weightedPartial_diag R n i f (n+i) hf)

theorem diffIncrement_diag (hf : ∀ j, Measurable (f j)) :
    Diagonal (fun z => U.diffIncrement R n i (fun j => f j z)) := by
  unfold diffIncrement
  by_cases h : i = 0
  · simp only [h,ite_true]
    exact (U.diffMass_diag R n _ f hf).sub (fixed _)
  simp only [h,ite_false]
  exact (U.diffMass_diag R n _ f hf).sub (U.diffMass_diag R n _ f hf)

def massSource (z : ℝ × ℝ) :=
  U.transported R n i U.reaction z - (U.diffIncrement R n i (fun j => U.flow j z)).dx z

theorem massSource_meas : Measurable (U.massSource R n i) :=
  (U.transported_meas R n i _ U.reaction_meas).sub (U.diffIncrement_diag R n i _ U.flow_meas).2

theorem massSource_off (hz : U.Values z) (hh : ¬ U.insideWindow R n i z) :
    U.massSource R n i z = 0 := by
  rw [massSource,U.transported_support R n i _ hz hh,U.diffIncrement_off R n i _ hz hh,sub_zero]
end Quadratic.Construction
end
end LSV.Calibration.CIR
