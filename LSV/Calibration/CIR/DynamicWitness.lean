/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainPulse

/-!
# Differentiating the two localized coefficients on continuous spatial sections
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


def dα (z : ℝ × ℝ) := U.curvature n i z * U.dLog n z
def dγ (z : ℝ × ℝ) := -U.ratio n z * U.dα n i z

theorem witness (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Witness c d (Chain.first (Bin.f i)) (U.ratioRep n) (U.α n i) (U.dα n i) ∧
    Witness c d (Chain.second (Bin.f i)) (U.ratioRep n) (U.γ n i) (U.dγ n i) := by
  unfold Witness
  rw [← eventually_and]
  filter_upwards [ae_mono H.times (U.sections n hw)] with t ht
  rw [← eventually_and]
  filter_upwards [ht.b.eq,ht.b.diff] with x hx hd
  change U.ratioRep n (t,x) = U.ratio n (t,x) at hx
  have he : row (U.logB n) t x = log (U.ratio n (t,x)) := by
    rw [← hx,ratioRep,log_exp]
    rfl
  have hf := ((Bin.smooth i).differentiable (by simp) _).hasDerivAt.comp x hd
  have hg := ((show ContDiff ℝ ∞ (deriv (Bin.f i)) from (Bin.smooth i).deriv').differentiable
    (by simp) _).hasDerivAt.comp x hd
  have ha := hf.add hg
  have hb := hd.exp.neg.mul hg
  have hp : 0 < U.ratio n (t,x) := hx ▸ (show 0 < U.ratioRep n (t,x) from exp_pos _)
  simp only [Function.comp_apply,Pi.neg_apply,he,exp_log hp] at ha hb
  refine ⟨⟨by rw [hx]; rfl,?_⟩,⟨by rw [hx]; rfl,?_⟩⟩
  · simp only [Chain.first,ratioRep,log_exp]
    refine ha.congr_deriv ?_
    dsimp only [dα,curvature,row]
    ring
  simp only [Chain.second,ratioRep,log_exp]
  refine hb.congr_deriv ?_
  dsimp only [dγ,dα,curvature,row]
  ring

theorem coefficient_integrable {g : Field} (hi : Integrable g U.law) :
    Integrable (fun z => U.α n i z*g z) U.law ∧
    Integrable (fun z => U.γ n i z*g z) U.law ∧
    Integrable (fun z => U.curvature n i z*g z) U.law := by
  obtain ⟨ha,hb,hc⟩ := U.fields_meas n i
  have he := U.paid_values.mono fun z hz => U.coefficient_size n i (.inl rfl) hz
  refine ⟨hi.bdd_mul ha.aestronglyMeasurable (he.mono fun _ h => h.1),
    hi.bdd_mul hb.aestronglyMeasurable (c := cap P n * (binCost P*Λ n)) ?_,
    hi.bdd_mul hc.aestronglyMeasurable (he.mono fun _ h => h.2.2)⟩
  filter_upwards [he,U.paid_values] with z h hz
  have hp := binCost_pos P
  have hl := zero_lt_one.trans_le (Λ_one n)
  exact h.2.1.trans (mul_le_mul_of_nonneg_right (U.ratio_bounds n hz).2 (by positivity))

end Quadratic.Construction
end
end LSV.Calibration.CIR
