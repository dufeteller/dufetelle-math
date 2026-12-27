/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTrace

/-!
# Equations (10.5) and (10.7) for the actual masses at every fixed scale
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

open Tensor (lift generator observable Regular)
open LSV.Interval (Point sliceAverage)
variable {u : ℝ → ℝ} {t : ℝ}


open scoped ContDiff
open Chain (smear rate action)

theorem trace (H : Interior D c d) (hw : Integrable U.burden U.law) (j : ℕ) (y : ℝ) :
    Chain.Trace (1/3) (cap P n) c d
      (fun t => smear (scalarScaledBump (radius j)) (U.densityMass n) (t,y))
      (fun t => smear (scalarScaledBump (radius j)) (U.densityMass 0) (t,y))
      (fun t => rate (U.densityFlow n) (U.densitySource n) j (t,y))
      (fun t => rate (U.densityFlow 0) (U.densitySource 0) j (t,y)) := by
  have hb := bump_regular j y
  have hs : uIcc c d ⊆ uIcc 0 D.T := by
    rw [uIcc_of_le H.lt.le,uIcc_of_le D.pos.le]
    exact Icc_subset_Icc H.pos.le H.le
  refine ⟨U.traceMass n (bump j y),U.traceMass 0 (bump j y),
    (U.temporal n hb).1.mono hs,(U.temporal 0 hb).1.mono hs,fun t ht =>
      U.trace_cone n hb (fun _ => scalarScaledBump_nonnegative _ (radius_pos j) _)
        (by simpa only [uIcc_of_le D.pos.le] using hs ht),?_⟩
  filter_upwards [ae_mono H.times (U.trace_mass n hb),ae_mono H.times (U.trace_mass 0 hb),
    (U.data n H hw).ratios,U.balance_five n hb H hw,U.balance_five 0 hb H hw]
    with t h₁ h₂ h₃ h₄ h₅
  rw [bump_dx] at h₄ h₅
  exact ⟨h₁,h₂,h₃.denom (radius_pos j) y,h₃.inside (radius_pos j) y,h₄,h₅⟩

theorem equations (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Chain.Equations (1/3) (cap P n) c d (U.densityMass n) (U.densityMass 0) (U.ratioRep n)
      (U.densityFlow n) (U.densityFlow 0) (U.densitySource n) (U.densitySource 0) :=
  ⟨U.data n H hw,U.terms n H hw,U.terms 0 H hw,
    fun j => ae_of_all _ (U.trace n H hw j)⟩

theorem chain_seven {f : ℝ → ℝ} {ψ η : Field} {L : ℝ}
    (H : Interior D c d) (hw : Integrable U.burden U.law) (hk : 0 < K)
    (hf : ContDiff ℝ ∞ f)
    (ht : ∀ᵐ y : ℝ, Chain.TimeTest c d (fun t => ψ (t,y)) (fun t => η (t,y)))
    (T : Chain.Cutoff c d K L ψ) (T' : Chain.Cutoff c d K L η) :
    action c d K ψ η (Chain.first f) (U.ratioRep n)
      (U.densityMass n) (U.densityFlow n) (U.densitySource n) +
    action c d K ψ η (Chain.second f) (U.ratioRep n)
      (U.densityMass 0) (U.densityFlow 0) (U.densitySource 0) = 0 :=
  Chain.lemma_six (U.equations n H hw) (by norm_num) H.lt.le hk
    (U.chain_budget n n H hk hw) (U.chain_budget n 0 H hk hw) hf ht T T'

end Quadratic.Construction
end
end LSV.Calibration.CIR
