/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicRemovalTest

/-!
# The error in the smooth approximation of log q and the signed pairing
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


abbrev residual (b : Field) := LogApprox.Flow.target U.F.q.q - b

theorem residual_smooth (A : LogApprox.Classical U.F.q D.a)
    (hb : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ b z) :
    ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ (U.residual b) z :=
  fun z hz => ((A.point hz).log (U.F.q.positive _ (Ioo_subset_Ioc_self hz) z.2).ne').sub (hb z hz)

theorem residual_time (A : LogApprox.Classical U.F.q D.a)
    (hb : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ b z) :
    ∀ᵐ z ∂U.law, time (U.residual b) z = U.β z-time b z := by
  filter_upwards [U.classical_beta A,U.interior_dates] with z h hz
  have hp : 0 < U.F.q.q z := U.F.q.positive _ (Ioo_subset_Ioc_self hz) z.2
  rw [h]
  exact (ht (U.residual_smooth A hb z hz)).unique
    (((ht (A.point hz)).log hp.ne').sub (ht (hb z hz)))

theorem residual_pair (he : ∀ᵐ z ∂U.law, time e z = U.β z-time b z)
    (ht : Integrable (fun z => time b z*U.jump n i z) U.law)
    (hx : Integrable (fun z => price e z*U.flowDelta n i z) U.law)
    (hr : Integrable (fun z => e z*U.sourceDelta n i z) U.law) :
    Integrable (U.responseTest n i e) U.law ∧
    (∫ z, U.responseTest n i e z ∂U.law) = U.part n i -
      ((∫ z, time b z*U.jump n i z ∂U.law) + (∫ z, price e z*U.flowDelta n i z ∂U.law) -
        ∫ z, e z*U.sourceDelta n i z ∂U.law) := by
  have hh : U.responseTest n i e =ᵐ[U.law] fun z => U.β z * U.jump n i z -
      (time b z*U.jump n i z + price e z*U.flowDelta n i z - e z*U.sourceDelta n i z) := by
    filter_upwards [he] with z hz
    dsimp only [responseTest,tested]
    rw [hz]
    ring
  have hi : Integrable (fun z => time b z*U.jump n i z +
      price e z*U.flowDelta n i z-e z*U.sourceDelta n i z) U.law := (ht.add hx).sub hr
  refine ⟨((U.part_int n i).sub hi).congr hh.symm,?_⟩
  rw [integral_congr_ae hh,integral_sub (U.part_int n i) hi,
    integral_sub (ht.fun_add hx) hr,integral_add ht hx]
  rfl

def endpointCost (P : Parameters) (T : ℝ) (m : ℕ) := 2*T^m*(2*(2*(C P.ν*(3*Bin.K*size P))))

theorem transferred (hw : Integrable U.burden U.law)
    (hk : endpointCost P D.T m ≤ K) (hl : 0 < l)
    (hs : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ e z)
    (hu : ∀ᵐ z ∂U.law, |e z| ≤ 2*l)
    (he : ∀ᵐ z ∂U.law, time e z = U.β z-time b z)
    (ht : Integrable (fun z => time b z*U.jump n i z) U.law)
    (hx : Integrable (fun z => price e z*U.flowDelta n i z) U.law) :
    Dynamic.Tuning.Transfer U.law K (Λ n) (U.part n i) l (U.jump n i) (U.flowDelta n i)
      (U.sourceDelta n i) (time b) (price e) e := by
  have hr : Integrable (fun z => e z*U.sourceDelta n i z) U.law :=
    (U.sourceDelta_integrable n i hw).bdd_mul ((U.smooth_meas hs).mono_ac U.F.paid_ac) hu
  obtain ⟨hi,h⟩ := U.residual_pair n i he ht hx hr
  unfold Dynamic.Tuning.Transfer
  rw [← h]
  refine (U.residual_test n i hw hs hl.le hu hi).trans ?_
  refine le_trans (b := endpointCost P D.T m * Λ n*l) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (zero_le_one.trans (Λ_one n))) hl.le)
  rw [U.power,endpointCost,width]
  exact le_of_eq (by ring)

end Quadratic.Construction
end
end LSV.Calibration.CIR
