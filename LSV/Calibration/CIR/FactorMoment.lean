/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorTransform
import LSV.Calibration.CIR.FactorSquare
import LSV.Calibration.CIR.SmallBall

/-!
# Uniform second moment on each date including the initial time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open FactorProbe HestonPreparation
variable {h} {r s t : ℝ}
namespace WeakSolution
variable (W : h.WeakSolution L)


def scale (P : Parameters) := P.σ^2/(2*P.κ)

def secondBudget (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  ∫ z, 8*((scale P+P.ν*scale P)^2+z.2^2) ∂(μ : Measure (ℝ × ℝ))

theorem scales (P : Parameters) (ht : 0 ≤ t) : P.c t ≤ scale P ∧ P.d t ≤ 1 := by
  refine ⟨div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (exp_pos _).le))
    (mul_nonneg two_pos.le P.hk.le),?_⟩
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.hk.le) ht)

include W in
theorem second_moment (hφ : V5.Tests.Core φ)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    Integrable (fun z => z.2^2) (h.ν t : Measure (ℝ × ℝ)) ∧
    (∫ z, z.2^2 ∂(h.ν t : Measure (ℝ × ℝ))) ≤ secondBudget P μ := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [← h₀,h.start]
    refine ⟨hi,integral_mono hi
      (((integrable_const ((scale P+P.ν*scale P)^2)).add hi).const_mul 8) ?_⟩
    intro z
    nlinarith [sq_nonneg z.2,sq_nonneg (scale P+P.ν*scale P)]
  have he := W.factor_transition hφ ⟨h₀,ht.2⟩
  have hm : Measurable (fun y : ℝ => y^2) := by fun_prop
  have hn : Measurable (fun y : ℝ => 8*((scale P+P.ν*scale P)^2+y^2)) := by fun_prop
  obtain ⟨hc,hd⟩ := scales P h₀.le
  have hh := he.second hc hd ((integrable_map_measure hm.aestronglyMeasurable
    measurable_snd.aemeasurable).mpr hi)
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hn.aestronglyMeasurable] at hh
  exact hh

include W in
theorem first_moment (hφ : V5.Tests.Core φ)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    Integrable (fun z => |z.2|) (h.ν t : Measure (ℝ × ℝ)) ∧
    (∫ z, |z.2| ∂(h.ν t : Measure (ℝ × ℝ))) ≤ 1+secondBudget P μ := by
  obtain ⟨hj,hb⟩ := W.second_moment hφ hi ht
  have hh := (integrable_const (1:ℝ)).fun_add hj
  have hu (z : ℝ × ℝ) : |z.2| ≤ 1+z.2^2 := by
    nlinarith [sq_nonneg (|z.2|-1),sq_abs z.2]
  have hk : Integrable (fun z => |z.2|) (h.ν t : Measure (ℝ × ℝ)) :=
    hh.mono' measurable_snd.norm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_abs];exact hu z)
  refine ⟨hk,(integral_mono hk hh hu).trans ?_⟩
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hb

end WeakSolution
end Limit

end Sequence

end
end LSV.Calibration.CIR
