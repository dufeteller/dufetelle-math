/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicScore

/-!
# Uniform high moments of the normalized price flux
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


def fluxMoment (C T j K : ℝ) (m : ℕ) :=
  C^j*2^j*(mass T m+LogApprox.fee T m j K*T)

theorem J_meas : Measurable U.J := Score.measurable (d := D.data P) U.F.q

theorem flux_moment (hp : 1 ≤ p) (hm : p/2 ≤ m) (hk : 0 ≤ K)
    (hu : V5.ScoreBands D.T p K (V5.scorePower U.F.q p))
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      Integrable (fun x => |U.F.q.score (t,x)|^p) (U.F.Z.Q t : Measure ℝ)) :
    Budget U.law (fun z => |U.J z|^p) (fluxMoment (Score.constant (D.target P)) D.T p K m) := by
  let C := Score.constant (D.target P)
  have hc : 0 ≤ C := by unfold C Score.constant; positivity
  have hh := (U.one_budget.add (U.scalar_moment hm hk hu hf)).scale
    (by positivity : 0 ≤ C^p*2^p)
  have hg : Measurable (fun z => |U.J z|^p) := (continuous_abs.measurable.comp U.J_meas).pow_const _
  obtain ⟨hi,hb⟩ := hh.dominate hg.aestronglyMeasurable (by
    filter_upwards [U.growth] with z hz
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),mul_assoc]
    have he := rpow_le_rpow (abs_nonneg (U.J z)) hz (zero_le_one.trans hp)
    rw [mul_rpow hc (by positivity)] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (one_add_rpow_le _ p (abs_nonneg _) (zero_le_one.trans hp)) (rpow_nonneg hc _)))
  exact ⟨hi,(le_abs_self _).trans hb⟩

theorem flux_square_moment (hp : 1 ≤ p) (hm : p ≤ m) (hk : 0 ≤ K)
    (hu : V5.ScoreBands D.T (2*p) K (V5.scorePower U.F.q (2*p)))
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      Integrable (fun x => |U.F.q.score (t,x)|^(2*p)) (U.F.Z.Q t : Measure ℝ)) :
    Budget U.law (fun z => (1+U.J z^2)^p)
      (2^p*(mass D.T m+fluxMoment (Score.constant (D.target P)) D.T (2*p) K m)) := by
  have h := U.flux_moment (by linarith : 1 ≤ 2*p) (by linarith) hk hu hf
  have hh := (U.one_budget.add h).scale (by positivity : (0:ℝ) ≤ 2^p)
  have hg : Measurable (fun z => (1+U.J z^2)^p) :=
    (measurable_const.add (U.J_meas.pow_const 2)).pow_const _
  obtain ⟨hi,hb⟩ := hh.dominate hg.aestronglyMeasurable (by
    filter_upwards with z
    rw [abs_of_nonneg (by positivity),rpow_mul (abs_nonneg _),Real.rpow_two,sq_abs]
    exact one_add_rpow_le _ p (sq_nonneg _) (zero_le_one.trans hp))
  exact ⟨hi,(le_abs_self _).trans hb⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
