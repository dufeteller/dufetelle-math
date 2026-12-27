/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorCorrection
import LSV.Calibration.CIR.InteriorTruncation

/-!
# Pairing the localized approximate time score with the jump equation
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


def bill (j : ℕ) (b e : Field) (z : ℝ × ℝ) :=
  trim D.T j (time b) z*U.jump n i z + trim D.T j (price e) z*U.flowDelta n i z -
    trim D.T j e z*U.sourceDelta n i z

def discrepancy (j : ℕ) (Q b e : Field) (z : ℝ × ℝ) :=
  U.localPart n i j z + U.correction n i j Q z - U.bill n i j b e z - U.extraFlux n i j e z

theorem discrepancy_eq (h : U.Decomposition s B l j Q b e) (z : ℝ × ℝ) :
    U.discrepancy n i j Q b e z =
      Gate.inside D.T j (U.responseTest n i e) (fun z => e z*U.flowDelta n i z) z := by
  unfold discrepancy localPart trim correction bill extraFlux Gate.inside responseTest Chain.tested
  by_cases hz : Gate.keep D.T j z = 0
  · simp [trim,hz]
  simp only [trim,h.identity z hz]
  ring

theorem discrepancy_bound (hw : Integrable U.burden U.law) (hl : 0 < l)
    (h : U.Decomposition s B l j Q b e) (hi : Integrable (U.discrepancy n i j Q b e) U.law) :
    |∫ z, U.discrepancy n i j Q b e z ∂U.law| ≤ endpointCost P D.T m*Λ n*l := by
  have he : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ e z := fun _ _ => h.smooth.contDiffAt
  have hu := SmoothCut.pos P.ν
  have hv := zero_lt_one.trans_le (width_one P n)
  have hk := zero_lt_one.trans_le Bin.K_one
  have hb : ∀ᵐ z ∂U.law, |e z*U.jump n i z| ≤ 2*l*(2*(C P.ν*(3*Bin.K*width P n))) := by
    filter_upwards [U.paid_values] with z hz
    rw [abs_mul]
    exact mul_le_mul (h.small z) (U.jump_bound n i hz) (abs_nonneg _) (by positivity)
  obtain ⟨hj,hk'⟩ := U.ends_bound j (f := fun z => e z * U.jump n i z) (by positivity)
    ((U.smooth_meas he).mul (U.jump_meas n i).aestronglyMeasurable) hb
  have hp := Gate.edge_pos D.pos j
  have H : Interior D (Gate.edge D.T j) (D.T-Gate.edge D.T j) :=
    ⟨hp,Gate.edge_lt D.pos j,sub_le_self _ hp.le⟩
  have hx := U.global_balance n i hw H (Gate.test_smooth D.pos U.F.m j he)
    (Gate.test_compact D.pos U.F.m j e) (fun _ ht => Gate.test_zero D.pos ht)
  have hh : (∫ z, z.1^U.F.m*U.discrepancy n i j Q b e z +
      Gate.ends D.T U.F.m j z*(e z*U.jump n i z) ∂U.F.prices) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hx
    filter_upwards [U.price_ac.ae_le U.interior_dates] with z hz
    rw [U.discrepancy_eq n i s h z]
    exact (Gate.expand D.pos he (U.jump n i) (U.flowDelta n i) (U.sourceDelta n i)
      U.F.m j hz).symm
  rw [integral_add ((U.F.paid_transfer _).1.mp hi) hj] at hh
  rw [law,(U.F.paid_transfer _).2,eq_neg_of_add_eq_zero_left hh,abs_neg]
  exact hk'.trans_eq (by rw [U.power,endpointCost,width]; ring)
end Quadratic.Construction
end
end LSV.Calibration.CIR
