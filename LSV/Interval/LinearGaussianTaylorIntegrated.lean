/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianEulerProfileIntegrable
import LSV.PlanarAdjointTaylorIntegrated

/-! Adapted from LSV.Classical.WholeSpaceGaussianTaylorIntegrated for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LSV
noncomputable section
namespace Interval.LinearCurve

variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : LinearCurve hT μ₀)

/-- The actual normalized Euler source has a common strong Taylor budget.
Joint integrability, almost-everywhere innovation integrability and the
strong L1 error are consequences of its proved Gaussian derivative
envelope. No remainder estimate is assumed. -/
theorem normalizedEulerGaussianSource_uniform_remainder_L1
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃Q : ℝ, 0≤Q ∧ ∀t∈Icc (0:ℝ) T, ∀h : ℝ, 0<h→h≤T→∀r : ℝ,
      Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          r w.1 w.2) (volume.prod volume) ∧
      (∀ᵐx ∂volume, Integrable (fun z =>
        planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          r x z) volume) ∧
      Integrable (fun x => ∫z,
        planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          r x z) volume ∧
      (∫x, ∫z,
        |planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          r x z|) ≤ |r|^3*Q/2 ∧
      (∫x, |∫z,
        planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          r x z|) ≤ |r|^3*Q/2 := by
  obtain ⟨Q,hQ,hbudget⟩ :=
    C.normalizedEulerGaussianSource_uniform_integrated_derivatives H  ε hε n
  refine ⟨Q,hQ,?_⟩
  intro t ht h hh hhT r
  let F := C.normalizedEulerGaussianSource H ε n t h
  have hF : ContDiff ℝ 3 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) :=
    C.normalizedEulerGaussianSource_joint_C3 H  ε hε n t h ht.1 hh hhT
  have hD (z : ℝ × ℝ) : Integrable (iteratedFDeriv ℝ 3 (fun x => F x z)) volume :=
    (C.normalizedEulerGaussianSource_C3_compact H  ε hε n t h ht.1 hh hhT z).2.2
      3 (by norm_num)
  have hb := hbudget t ht h hh hhT 3 (by norm_num)
  have hi := planarAdjointSourceRemainder_integrated_L1 F hF hD hb.2.1 r
  have hle : |r|^3/2 * (∫z, ‖z‖^3 *
      ∫x, ‖iteratedFDeriv ℝ 3 (fun y => F y z) x‖) ≤ |r|^3*Q/2 := by
    calc
      _ ≤ |r|^3/2 * Q := mul_le_mul_of_nonneg_left hb.2.2 (by positivity)
      _ = _ := by ring
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1.trans hle,hi.2.2.2.2.trans hle⟩

/-- With the Euler displacement r = sqrt h, the same fixed budget gives
an h times sqrt h strong remainder for every admissible time cell. -/
theorem normalizedEulerGaussianSource_uniform_euler_remainder_L1
    (H : C.Equation) (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃Q : ℝ, 0≤Q ∧ ∀t∈Icc (0:ℝ) T, ∀h : ℝ, 0<h→h≤T→
      Integrable (fun x => ∫z,
        planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          (Real.sqrt h) x z) volume ∧
      (∫x, |∫z,
        planarAdjointSourceRemainder (C.normalizedEulerGaussianSource H ε n t h)
          (Real.sqrt h) x z|) ≤ Q/2*h*Real.sqrt h := by
  obtain ⟨Q,hQ,hbudget⟩ :=
    C.normalizedEulerGaussianSource_uniform_remainder_L1 H  ε hε n
  refine ⟨Q,hQ,?_⟩
  intro t ht h hh hhT
  have hi := hbudget t ht h hh hhT (Real.sqrt h)
  refine ⟨hi.2.2.1,hi.2.2.2.2.trans_eq ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg h), pow_succ, Real.sq_sqrt hh.le]
  ring

end Interval.LinearCurve
end
end LSV
