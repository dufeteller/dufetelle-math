/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedSupport

/-!
# First variation of the homogeneous increment in a general mass direction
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

variable (f : ℕ → Field)


def logDir (z : ℝ × ℝ) (j : ℕ) := f j z/U.layer j z
def dKept (z : ℝ × ℝ) := U.keptPartial R n (U.logDir f z) i z

def carried (z : ℝ × ℝ) :=
  f (n+i) z*(U.kept R n i).value z + U.layer (n+i) z*U.dKept R n i f z

def transported (z : ℝ × ℝ) :=
  U.carried R n (i+1) f z - (if i = 0 then 0 else U.carried R n i f z)

theorem dKept_meas (hf : ∀ j, Measurable (f j)) :
    Measurable (U.dKept R n i f) :=
  U.keptPartial_meas R n i _ (fun j => (hf j).div (U.layer_meas _))

theorem carried_meas (hf : ∀ j, Measurable (f j)) :
    Measurable (U.carried R n i f) :=
  ((hf _).mul (U.kept R n i).measurable).add
    ((U.layer_meas _).mul (U.dKept_meas R n i f hf))

theorem transported_meas (hf : ∀ j, Measurable (f j)) :
    Measurable (U.transported R n i f) := by
  unfold transported
  by_cases h : i = 0
  · simp only [h,ite_true,sub_zero]
    exact U.carried_meas R n _ f hf
  simp only [h,ite_false]
  exact (U.carried_meas R n (i+1) f hf).sub (U.carried_meas R n i f hf)

theorem transported_support (hz : U.Values z) (hh : ¬ U.insideWindow R n i z) :
    U.transported R n i f z = 0 := by
  unfold insideWindow at hh
  push Not at hh
  obtain ⟨j,h₁,h₂,h₃⟩ := hh
  obtain ⟨ha,hb⟩ := U.partial_off R n i (U.logDir f z) hz h₁ h₂ h₃
  obtain ⟨hc,hd⟩ := U.partial_off R n (i+1) (U.logDir f z) hz h₁ (by omega) h₃
  simp [transported,carried,dKept,ha,hb,hc,hd]

theorem initial_clear (hz : U.Values z) : z ∉ U.crossingSet R n (n+1) := by
  obtain ⟨Q,_,_,hL,_⟩ := hz.profile
  intro h
  have hh : R.Cross n (n+1) (SmoothCut.L Q) := by
    rw [show SmoothCut.L Q = fun j => U.layer j z from funext hL]
    exact h
  have := R.height_test hh
  have := R.gap_pos
  omega

theorem transported_initial (hz : U.Values z) :
    U.transported R n 0 f z = (f (n+1) z-f n z) + (U.logStep n).value z*f (n+1) z -
      (U.layer (n+1) z-U.layer n z)*(f n z/U.layer n z) := by
  have he := U.partial_stable R n 0 (U.logDir f z) hz (U.initial_clear R n hz)
  simp only [transported,carried,dKept,he,ite_true,sub_zero,Nat.add_zero,kept,
    Truncated.Test.mul,(U.initial_window R n hz).1,mul_one]
  simp only [keptPartial,logDir]
  have ha := (U.layer_bounds (n+1) hz).1.1
  have hb := (U.layer_bounds n hz).1.1
  field_simp
  ring

theorem transported_later (hi : 0 < i) :
    U.transported R n i f z =
      (f (n+i+1) z-f (n+i) z)*(U.kept R n i).value z +
      (U.layer (n+i+1) z-U.layer (n+i) z)*U.dKept R n i f z -
      (f (n+i+1) z*(U.discarded R n i).value z +
      U.layer (n+i+1) z*(U.dKept R n i f z-U.dKept R n (i+1) f z)) := by
  simp only [transported,carried,hi.ne',ite_false,discarded,Truncated.Test.sub,
    Nat.add_assoc]
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
