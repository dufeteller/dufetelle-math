/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingFlux

/-!
# The variance as a time-dependent multiplier of the price equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable {b : Field} {s : ℝ}


structure Transport (d : V5.Data) where
  a : Field
  r : Field
  u : Field
  mult : Multiplier d.T a
  temporal : Bdd r
  spatial : Bdd u
  dt : Timed d.T a r
  dx : ∀ᵐ t ∂times d.T, SectionDerivative univ (fun y => a (t,y)) (fun y => u (t,y))
  cont : ∀ t ∈ Icc 0 d.T, Continuous (fun y => a (t,y))
  agree : ∀ᵐ t ∂times d.T, ∀ x, a (t,x) = d.a (t,x)

def against (k : ℝ → ℝ) (x : ℝ) (f : Field) : Field := fun z => k (x-z.2)*f z

theorem against_bdd (hc : Continuous k) (hk : HasCompactSupport k) (x : ℝ) (hf : Bdd f) :
    Bdd (against k x f) := by
  obtain ⟨C,hb⟩ := hk.exists_bound_of_continuous hc
  have hh : Bdd (fun z => k (x-z.2)) := ⟨hc.measurable.comp (measurable_const.sub measurable_snd),
    C,(norm_nonneg _).trans (hb 0),fun _ => hb _⟩
  exact hh.mul hf

namespace Transport
variable (A : Transport d)

def slope (k : ℝ → ℝ) (x : ℝ) : Field :=
  fun z => against k x A.u z - against (deriv k) x A.a z

theorem probe (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (x : ℝ) :
    Probe d.T (against k x A.a) (against k x A.r) (A.slope k x) := by
  have hb := A.mult.bound
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  refine ⟨against_bdd hc.continuous hk x hb,against_bdd hc.continuous hk x A.temporal,
    (against_bdd hc.continuous hk x A.spatial).sub (against_bdd hd.continuous hk.deriv x hb),
    fun y => ?_,?_,fun t ht =>
      (hc.continuous.comp (continuous_const.sub continuous_id)).mul (A.cont t ht),
    fun t _ => (test_support hk x).mul_right⟩
  · have hl : AbsolutelyContinuousOnInterval (fun _ : ℝ => k (x-y)) 0 d.T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ⟨hl.fun_mul (A.dt y).1, (A.dt y).2.mono fun _ h => h.const_mul (k (x-y))⟩
  filter_upwards [A.dx] with t ht
  refine ((reflected hc x).mul ht).replace EventuallyEq.rfl ?_
  filter_upwards with y
  unfold slope against
  ring

def source (z : ℝ × ℝ) := A.r z - Score.J d q z*A.u z/2
def drift (z : ℝ × ℝ) := Score.J d q z*A.a z/2

def velocity (k : ℝ → ℝ) (z : ℝ × ℝ) :=
  averageLaw Q k (A.source q) z + averageLaw Q (deriv k) (A.drift q) z

theorem source_meas : Measurable (A.source q) :=
  A.temporal.meas.sub (((Score.measurable q).mul A.spatial.meas).div_const _)

theorem drift_meas : Measurable (A.drift q) :=
  ((Score.measurable q).mul A.mult.bound.meas).div_const _

include H in
theorem source_integrable : Integrable (A.source q) (occupation d.T Q hQ.1) :=
  (A.temporal.integrable measurable_id).sub
    ((right_bdd (flux_integrable H q hQ) A.spatial).div_const _)

include H in
theorem drift_integrable : Integrable (A.drift q) (occupation d.T Q hQ.1) :=
  (right_bdd (flux_integrable H q hQ) A.mult.bound).div_const _

end Transport

end Fisher

end
end LSV.Calibration.CIR
