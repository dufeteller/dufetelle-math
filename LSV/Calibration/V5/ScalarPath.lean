/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Hypotheses
import LSV.Interval.PathHorizon
import LSV.ScalarEulerFokkerPlanck
import LSV.ScalarPathMarginalEquation

/-!
# Scalar path law under (H)

Only the spatial Lipschitz bound is used to pass the generator to the
Euler limit. Keeping the time dependence measurable permits restarts.
-/

open MeasureTheory Set Real Filter
open scoped Topology NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

def PriceEquation (a : ℝ × ℝ → ℝ) (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) : Prop :=
  Continuous Q ∧
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t ∈ Icc 0 T,
    (∫ x, f x ∂(Q t : Measure ℝ)) = (∫ x, f x ∂(Q 0 : Measure ℝ)) +
      ∫ s in 0..t, ∫ x, a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(Q s : Measure ℝ)

theorem scalar_path {a : ℝ × ℝ → ℝ} (ha : Measurable a)
    {T lo hi : ℝ} (hT : 0 < T) (hlo : 0 < lo)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc lo hi)
    {L : ℝ≥0} (hl : ∀ t ∈ Icc 0 T, LipschitzWith L (fun x => a (t,x)))
    (μ : ProbabilityMeasure ℝ) :
    ∃ ν : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ),
      scalarPathMarginal T hT.le ν 0 = μ ∧ PriceEquation a T (scalarPathMarginal T hT.le ν) := by
  let c : OriginalLSVCoefficientValues := {
    Interval.pathHorizon T with
    a := a
    amin := lo
    amax := hi
    amin_pos := hlo
    amin_le_amax := (hb 0 ⟨le_rfl,hT.le⟩ 0).1.trans (hb 0 ⟨le_rfl,hT.le⟩ 0).2
    a_measurable := ha
    a_bounds := hb }
  have he : ∀ᵐ t ∂volume, LipschitzWith L
      (fun x => extendedFactorDiffusion c.T c.amin c.a (t,x)) := by
    refine ae_of_all _ fun t => ?_
    change LipschitzWith L (fun x => extendedFactorDiffusion T lo a (t,x))
    by_cases ht : t ∈ Icc 0 T
    · simpa only [extendedFactorDiffusion,ite_eq_left ht] using hl t ht
    simpa only [extendedFactorDiffusion,ite_eq_right ht] using
      (LipschitzWith.const lo).weaken (show 0 ≤ L from bot_le)
  obtain ⟨ν,_,_,_,h₀,h⟩ := c.scalarEuler_exists_fokkerPlanck_path_law_of_lipschitz hT L he μ
  refine ⟨ν,?_,scalarPathMarginal_continuous T hT.le ν,?_⟩
  · rw [scalarPathMarginal_of_mem T hT.le ν ⟨0,le_rfl,hT.le⟩]
    exact h₀
  intro f hf hk t ht
  have h₁ := (contDiff_infty_iff_deriv.mp hf).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  let g := fun x => deriv (deriv f) x - deriv f x
  have hg : Continuous g := h₂.continuous.sub h₁.continuous
  obtain ⟨B,hB⟩ := hg.bounded_above_of_compact_support (hk.deriv.deriv.sub hk.deriv)
  obtain ⟨C,hC⟩ := hf.continuous.bounded_above_of_compact_support hk
  exact c.scalarPathMarginal_original_equation hT.le ν ⟨t,ht⟩ g hg.measurable B
    (fun x => by simpa only [Real.norm_eq_abs] using hB x)
    f hf.continuous.measurable C (fun x => by simpa only [Real.norm_eq_abs] using hC x)
    (h ⟨t,ht⟩ f hf hk)

variable {d : Data}

theorem Target.lipschitz (H : Target d) (t : ℝ) (ht : t ∈ Icc 0 d.T) :
    LipschitzWith (Real.toNNReal H.K) (fun x => d.a (t,x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact (H.lip t ht x y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

theorem Target.scalar_path (H : Target d) (μ : ProbabilityMeasure ℝ) :
    ∃ ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),
      scalarPathMarginal d.T d.T_pos.le ν 0 = μ ∧
      PriceEquation d.a d.T (scalarPathMarginal d.T d.T_pos.le ν) :=
  V5.scalar_path d.ma d.T_pos H.amin_pos H.bounds H.lipschitz μ

end
end LSV.Calibration.V5
