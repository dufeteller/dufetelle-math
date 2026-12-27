/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungQuotient
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Ordinary, biased and product coordinates in Section 7.8
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


open Rigidity (Admissible)

def R (f : ℝ → ℝ) (a : Sample) := ∫ y, f y ∂draw a
def S (f : ℝ → ℝ) (a : Sample) := ∫ y, f y ∂sizeBiased a

theorem R_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (R f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

theorem S_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (S f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

theorem R_bound {f : ℝ → ℝ} (h : ∀ y, ‖f y‖ ≤ C) (a : Sample) : ‖R f a‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans (by simp)

theorem S_bound {f : ℝ → ℝ} (h : ∀ y, ‖f y‖ ≤ C) (a : Sample) : ‖S f a‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans (by simp)

theorem numerator (g : ℝ → ℝ) (a : Sample) (ha : Admissible a.state) :
    R (fun y => y*g y) a = a.mean*S g a := by
  have hb : Rigidity.Bias (draw a) (sizeBiased a) a.mean := ha.bias
  have hn : 0 ≤ᵐ[draw a] id := hb.lives.mono fun _ hy => hy.le
  have he := integral_withDensity_ofReal (draw a) id measurable_id.aemeasurable hn g
  change (∫ y, g y ∂Rigidity.tilt (draw a) id) = _ at he
  rw [hb.law,integral_smul_measure,ENNReal.toReal_ofReal hb.positive.le,smul_eq_mul] at he
  exact he.symm

variable {f g : ℝ → ℝ}

theorem weak_R (hf : Continuous f) (hc : HasCompactSupport f) : L.Weak (R f) :=
  L.weighted (readLaw (ofCompactSupport f hf hc))

theorem weak_S (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hg : Continuous g) (hc : HasCompactSupport g) : L.Weak (S g) := by
  let k := ofCompactSupport g hg hc
  let u := ofCompactSupport (fun y => y*g y) (continuous_id.mul hg) hc.mul_left
  exact L.quotient hi (S_meas hg.measurable) (S_bound k.norm_coe_le_norm) (readLaw u)
    (numerator g)

theorem weak_product (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) :
    L.Weak (fun a => R f a*S g a) := by
  let h := ofCompactSupport f hf hc
  let k := ofCompactSupport g hg hd
  let u := ofCompactSupport (fun y => y*g y) (continuous_id.mul hg) hd.mul_left
  refine L.quotient hi ((R_meas hf.measurable).mul (S_meas hg.measurable))
    (C := ‖h‖*‖k‖) ?_ (readLaw h * readLaw u) ?_
  · intro a
    rw [norm_mul]
    exact mul_le_mul (R_bound h.norm_coe_le_norm a) (S_bound k.norm_coe_le_norm a)
      (norm_nonneg _) (norm_nonneg _)
  intro a ha
  change R f a*R (fun y => y*g y) a = _
  rw [numerator g a ha,mul_left_comm]

end Young

end FirstMoment

end
end LSV.Calibration.CIR
