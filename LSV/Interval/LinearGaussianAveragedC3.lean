/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PlanarCellC3
import LSV.Interval.LinearGaussianLocalizedC3Budgets
import LSV.SpatialC3IteratedBounds

/-! Adapted from LSV.Classical.WholeSpaceGaussianAveragedC3 for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : LinearCurve hT μ₀)

/-- The actual drift and covariance cell averages of the localized
Gaussian Euler scheme are C3 for every time cell of positive length.
One constant bounds all six jets and their genuine first derivatives,
uniformly in the cell start, length and spatial position. Only the
normalized bound on the means is used. -/
theorem localizedGaussianEuler_averaged_uniform_C3 (H : C.Equation)
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ, 0 ≤ K ∧ ∀t h : ℝ, 0 < h →
      (∀i : Fin 2, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) j) z K) ∧
      (∀i : Fin 3, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) j) z K) := by
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianField_uniform_global_C3_budget H  ε hε m
  exact ⟨K,hK,(C.localizedGaussianField H ε m).eulerAveragedCoefficients_uniform_C3 K hk⟩

/-- Operator norms, rather than only coordinate derivatives: the same
actual averages have a uniform bound on iterated derivatives of every
order through three. These bounds do not deteriorate as the mesh tends
to zero. The constants may depend on epsilon and the localization. -/
theorem localizedGaussianEuler_averaged_iteratedFDeriv_uniform (H : C.Equation)
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃B : ℝ, 0 ≤ B ∧ ∀t h : ℝ, 0 < h →
      (∀i : Fin 2, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) ∧
        ∀n : ℕ, n ≤ 3 → ∀z,
          ‖iteratedFDeriv ℝ n ((C.localizedGaussianField H ε m).eulerAveragedDrift t h i) z‖ ≤ B) ∧
      (∀i : Fin 3, ContDiff ℝ 3 ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) ∧
        ∀n : ℕ, n ≤ 3 → ∀z,
          ‖iteratedFDeriv ℝ n ((C.localizedGaussianField H ε m).eulerAveragedCovariance t h i) z‖ ≤ B) := by
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianEuler_averaged_uniform_C3 H  ε hε m
  refine ⟨4*K,by positivity,?_⟩
  intro t h hh
  constructor
  · intro i
    have H := (hk t h hh).1 i
    exact ⟨H.1,fun n hn z => spatial_iteratedFDeriv_le_of_jet_C1 _ H.1 z K
      (fun j => H.2 j z) n hn⟩
  · intro i
    have H := (hk t h hh).2 i
    exact ⟨H.1,fun n hn z => spatial_iteratedFDeriv_le_of_jet_C1 _ H.1 z K
      (fun j => H.2 j z) n hn⟩

end Interval.LinearCurve
end
end LSV
