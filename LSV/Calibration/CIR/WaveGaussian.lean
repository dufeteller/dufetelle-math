/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarTransition

/-!
# Gaussian price reference for the oscillatory counterexamples
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}


def base (z : Pt) :=
  (√(2*π*(1+z.1)))⁻¹ * exp (-(z.2+z.1/2)^2/(2*(1+z.1)))

theorem base_pos (ht : 0 ≤ t) (x : ℝ) : 0 < base (t,x) := by
  unfold base
  dsimp only
  positivity

theorem base_smooth {z : Pt} (hz : 0 ≤ z.1) : ContDiffAt ℝ ∞ base z := by
  have hp : 0 < 2*π*(1+z.1) := by positivity
  have hm : 0 < 2*(1+z.1) := by positivity
  have h := sqrt_pos.mpr hp
  unfold base
  fun_prop (disch := positivity)

theorem base_meas : Measurable base := by unfold base; fun_prop

theorem from_start (ht : 0 ≤ t) (x : ℝ) :
    V5.start (fun _ => 1) (1/2) (1+t,x) = base (t,x) := by
  unfold V5.start V5.transition scalarSignedParametrix signedPicardKernel
  rw [tsum_eq_single 0]
  · simp only [signedParabolicPicard,scalarFrozenSignedKernel,
      scalarTerminalFrozenGaussian_forward_formula,scalarFrozenVariance,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero,mul_one,ProbabilityTheory.gaussianPDFReal,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 1+t),base]
    rw [show (1:ℝ)/2-(1+t)/2 = -(t/2) by ring,sub_neg_eq_add]
  intro n hn
  cases n with
  | zero => contradiction
  | succ n =>
    simp [signedParabolicPicard,signedParabolicConvolution,scalarFrozenSignedDefect,scalarTerminalDefect]

theorem reference :
    ∃ Q : ℝ → ProbabilityMeasure ℝ, PriceEquation (fun _ => 1) 1 Q ∧
      ∀ t ∈ Icc (0:ℝ) 1, SliceLaw (Q t) (fun x => base (t,x)) := by
  let H : Elliptic (fun _ => 1) 2 := ⟨1,1,0,one_pos,measurable_const,
    fun _ _ _ => ⟨le_rfl,le_rfl⟩,fun _ _ => LipschitzWith.const _⟩
  obtain ⟨_,_,G⟩ := H.transitions (by norm_num)
  obtain ⟨Q,hQ,hq⟩ := G.laws (1/2)
  refine ⟨scalarTimeShiftCurve Q 1,⟨hQ.1.comp (continuous_const.add continuous_id),?_⟩,?_⟩
  · have hh := scalar_compact_equation_timeShift Q hQ.1 _ H.measurable 2 1 one_pos.le
      (by simp) hQ.2 1 (by norm_num)
    rw [show (2:ℝ)-1=1 by norm_num] at hh
    exact hh
  intro t ht
  have hx := hq (1+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [scalarTimeShiftCurve,from_start ht.1] using hx

end Wave
end
end LSV.Calibration.CIR
