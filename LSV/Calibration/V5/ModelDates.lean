/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalCIR
import LSV.Calibration.V5.BergomiTheorem
import LSV.Calibration.V5.SABRTheorem
import LSV.Calibration.V5.JacobiTheorem
import LSV.Calibration.V5.DateMean

/-!
# Fixed-date integrability for the variance loadings
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

open LSV.Interval (Profile UpperCut primitive plateauTest)

open LSV.Interval (cutoff cutoff_antitone primitive_bounds primitive_deriv)
open ProbabilityTheory LSV.Interval.Clock

open LSV.Interval.Corollaries.Powers


namespace SABR

theorem finite {F : Inputs} {m t : ℝ} {hm : 4 < m} {A : Target (data F)}
    {B : Bounds (potential F hm) (directions F)}
    (S : Solution A B μ Q) (hi : Interval.Multiplicative.Initial μ m) (ht : t ∈ Icc 0 F.T) :
    S.FiniteAt t := by
  have hμ : (potential F hm).Initial μ := (reference F).initial (by linarith : 2 < m) hi
  refine S.finite_of_dominated ht hμ (K := 1) (fun x y hy => ?_)
  change y^2 ≤ 1*W m m y
  rw [one_mul,← rpow_two]
  exact power hy (by linarith) (by linarith)

end SABR

namespace Bergomi

theorem finite {F : Inputs} {l t : ℝ} {hl : 2*F.γ < l} {A : Target (data F)}
    {B : Bounds (potential F (positive F hl)) (directions F)}
    (S : Solution A B μ Q) (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
    (hx : Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 F.T) :
    S.FiniteAt t := by
  have hi : (potential F (positive F hl)).Initial μ := by
    refine ⟨ae_of_all _ (fun _ => mem_univ _),hx,(integrable_const (U l 0)).congr ?_⟩
    filter_upwards [hs] with w hw
    rw [hw]
    rfl
  refine S.finite_of_dominated ht hi (K := curve F t) (fun x y _ => ?_)
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ?_).trans (controls l y)) (curve_pos F ht).le
  rw [abs_mul,abs_of_pos (positive F hl)]
  refine (le_abs_self (F.γ*y)).trans ?_
  rw [abs_mul,abs_of_pos F.hg]
  exact mul_le_mul_of_nonneg_right (by linarith [F.hg]) (abs_nonneg _)

end Bergomi

namespace Jacobi.Orders

theorem finite {F : Inputs} {O : Orders F} {t : ℝ} {A : Target (data F)}
    {B : Bounds O.potential (directions F)} (S : Solution A B μ Q)
    (hi : O.Initial μ) (ht : t ∈ Icc 0 F.T) : S.FiniteAt t := by
  refine S.finite_of_dominated ht (O.initial hi) (K := F.hi) (fun x y hy => ?_)
  exact hy.2.le.trans (le_mul_of_one_le_right (hi_pos F).le (O.one hy))

end Jacobi.Orders

namespace CIRLoading.Orders

theorem heston_finite {F : Inputs} {O : Orders F} {t : ℝ} {A : Target (data F)}
    {B : Bounds O.potential (directions F)} (S : Solution A B μ Q)
    (hi : O.Initial μ) (ht : t ∈ Icc 0 F.T) (hg : F.g₂ = 0) : S.FiniteAt t := by
  refine S.finite_of_dominated ht (O.initial hi) (K := F.g₁^2) (fun x y hy => ?_)
  change variance F y ≤ F.g₁^2*W O.m O.p y
  rw [decomposition F hy,hg]
  simpa using mul_le_mul_of_nonneg_left (O.linear hy) (sq_nonneg F.g₁)

end CIRLoading.Orders

end
end LSV.Calibration.V5
