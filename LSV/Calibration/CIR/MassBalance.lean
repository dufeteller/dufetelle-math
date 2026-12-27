/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassExpansion

/-!
# The homogeneous balance for a mass multiplied by an expression of the log ratios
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
open Chain (area line spanTime row smear rate Pulse)
variable {c d L : ℝ} {ι : Type} [Fintype ι] (s : ι → ℕ) {o : ι}

open Truncated (Expr Test)
open scoped ContDiff
variable (u : Expr ι) (j : ι)

open Chain.Many (dot correction)
open Truncated.Expr (basis)
variable [DecidableEq ι]


def exprMass (z : ℝ × ℝ) := U.layer (s j) z * (U.expression s u).value z
def exprFlux (z : ℝ × ℝ) := (U.applied s u j U.flow z).value z
def exprSource (z : ℝ × ℝ) := (U.applied s u j U.reaction z).value z -
  (U.applied s u j U.flow z).dx z

variable {ψ η χ : Field}

theorem expression_balance (ho : s o = 0) (H : Interior D c d) (hw : Integrable U.burden U.law)
    (T : Pulse c d K L ψ η χ) :
    let a := fun z => U.F.q.q z * Chain.tested ψ η χ (U.exprMass s u j) (U.exprFlux s u j)
      (U.exprSource s u j) z
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 := by
  obtain ⟨M,hs⟩ := u.law j o (b := fun i => cap P (s i))
    (a := fun _ => 1/3) (fun _ => by norm_num)
  let A := U.exprA s u j
  let W := U.exprW s u j
  have hh := U.mass_balance s ho H hw T hs
    (fun i => (u.variation j (basis i)).measurable)
    (fun i => (u.variation j (basis i)).smooth (fun _ => by norm_num))
    (A := A) (W := W)
    (fun i => U.expression_witness s (u.variation j (basis i)) H hw)
    (fun i => U.expression_costs s (u.variation j (basis i)) i H hw)
  let g := Chain.tested ψ η χ (dot A (U.densityMass ∘ s)) (dot A (U.densityFlow ∘ s))
    (correction A W (U.densityFlow ∘ s) (U.densitySource ∘ s))
  have he : g =ᵐ[area c d] (fun z => U.F.q.q z * Chain.tested ψ η χ
      (U.exprMass s u j) (U.exprFlux s u j) (U.exprSource s u j) z) := by
    filter_upwards [U.local_ae H U.paid_values] with z hz
    have hf : dot A (U.densityFlow ∘ s) z = U.F.q.q z * U.exprFlux s u j z :=
      U.dot_applied s u j hz U.flow
    have hr : dot A (U.densitySource ∘ s) z = U.F.q.q z * (U.applied s u j U.reaction z).value z :=
      U.dot_applied s u j hz U.reaction
    unfold g Chain.tested correction
    rw [hf,hr,U.dot_dx s u j,U.dot_layer s u j hz]
    unfold exprMass exprSource
    ring
  exact ⟨hh.1.congr he,(integral_congr_ae he.symm).trans hh.2⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
