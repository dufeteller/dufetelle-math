/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicAbsorption

/-!
# Conditional uniform energy for the quadratic regularizations in Theorem 4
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


variable (s : Dynamic.Tuning p 1 (decay P))

theorem uniform_energy (D : Market) (K B J : ℝ) (hJ : 0 < J)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) (hm : threshold s ≤ m) :
    ∃ C : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m,
        LogApprox.Classical U.F.q a → U.N ≤ B+J*U.signed → U.InverseMoment p K →
        U.N ≤ C := by
  obtain ⟨L,hL⟩ := uniform_signed s D K hi m hm (1/(2*J)) (by positivity)
  refine ⟨2*(B+J*L),?_⟩
  intro a A ha V hv hh h
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hL A ha V hv h)) hJ.le
  have hj : J*(1/(2*J)*V.N+L) = V.N/2+J*L := by field_simp
  linarith only [hh,he,hj]

/-- The order of the time weight depends only on the inverse moment
exponent and the CIR index. The bounds need no uniform control of the
second derivatives of the smooth targets. -/
theorem conditional_energy (P : Parameters) (hp : 2 < p) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ (D : Market) {k : ℝ≥0}, D.Spatial k →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)},
      Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)) →
      (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2) →
      Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)) →
      ∀ m : ℕ, M ≤ m → ∃ B > (0:ℝ), ∃ J > (0:ℝ),
        (∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
          Fisher.SpatialSecond D.T a →
          ∃ U : Construction (D.withTarget A) P μ m, U.N ≤ B+J*U.signed) ∧
        ∀ K : ℝ, ∃ C : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
          ∀ U : Construction (D.withTarget A) P μ m,
            LogApprox.Classical U.F.q a → U.N ≤ B+J*U.signed → U.InverseMoment p K → U.N ≤ C := by
  obtain ⟨s⟩ := Dynamic.tuning (by norm_num : (1:ℝ)/2 ≤ 1) (by linarith : 2*1 < p) (decay_pos P)
  have he : 2 ≤ threshold s := le_max_of_le_right (by linarith [s.large])
  refine ⟨_,he,?_⟩
  intro D k hr μ hx hy hi m hm
  have hm' : 2 ≤ m := by exact_mod_cast he.trans hm
  obtain ⟨B,hB,J,hJ,h⟩ := Quadratic.uniform P D hr hm' hx hy hi
  exact ⟨B,hB,J,hJ,h,fun K => uniform_energy s D K B J hJ hi hm⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
