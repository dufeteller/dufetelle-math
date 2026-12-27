/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassProducts

/-!
# Recovering density, flux and source by contracting the coefficient tests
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


def exprA (i : ι) := (U.expression s (u.variation j (basis i))).value
def exprW (i : ι) := (U.expression s (u.variation j (basis i))).dx

def applied (f : ℕ → Field) (z : ℝ × ℝ) :=
  U.expression s (u.variation j (fun i => f (s i) z))

theorem dot_applied (hz : U.Values z) (f : ℕ → Field) :
    dot (U.exprA s u j) (fun i z => U.F.q.q z*f (s i) z) z =
      U.F.q.q z * (U.applied s u j f z).value z := by
  simp only [dot,exprA,applied,← U.expression_mass s _ hz]
  rw [u.variation_sum j (fun i => f (s i) z),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dot_layer (hz : U.Values z) :
    dot (U.exprA s u j) (U.densityMass ∘ s) z =
      U.F.q.q z * (U.layer (s j) z * (U.expression s u).value z) := by
  refine (U.dot_applied s u j hz U.layer).trans ?_
  have hp (i) := (U.layer_bounds (s i) hz).1.1
  simp only [applied,← U.expression_mass s _ hz,Expr.variation,Expr.eval,u.euler j hp,add_zero]

theorem dot_dx :
    dot (U.exprW s u j) (U.densityFlow ∘ s) z =
      U.F.q.q z * (U.applied s u j U.flow z).dx z := by
  let g := U.logTest ∘ s
  let f := fun (y : ℝ) (i : ι) => exp ((g i).value z + y * (g i).dx z)
  have he (i k) : log (f 0 i)-log (f 0 k) = (g i).value z - (g k).value z := by
    simp [f]
  have hd (i k) : HasDerivAt (fun y => log (f y i) - log (f y k))
      ((g i).dx z - (g k).dx z) 0 := by
    simp only [f,log_exp]
    have ha (l) := ((hasDerivAt_id' (0:ℝ)).mul_const ((g l).dx z)).const_add ((g l).value z)
    have h := (ha i).sub (ha k)
    simp only [one_mul] at h
    exact h
  have hh := u.test_sum j (fun i => U.flow (s i) z) g he hd
  simp only [dot,exprW,applied,expression,densityFlow,Function.comp_apply]
  rw [hh,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Quadratic.Construction
end
end LSV.Calibration.CIR
