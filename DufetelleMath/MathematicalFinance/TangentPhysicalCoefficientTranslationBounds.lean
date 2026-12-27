/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentPhysicalCoefficientJets
import DufetelleMath.MathematicalFinance.PeriodicCoefficientLipschitz

/-! Uniform spatial increments of the physical weak tangent coefficients. -/

open LSV LSV.CommonMarginal
open scoped ContDiff NNReal

namespace DufetelleMath.MathematicalFinance

/-- Second-order primitive spatial jets give a common coefficient bound
and a common spatial Lipschitz constant through a compact physical path. -/
theorem exists_uniform_tangentCurrentCoefficient_lipschitz {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity 2 d) :
    ∃ C B : ℝ≥0,
      (∀ p i z, ‖tangentCurrentCoefficientVector (d p) z i‖ ≤ C) ∧
      (∀ p i, LipschitzWith B (fun z => tangentCurrentCoefficientVector (d p) z i)) := by
  classical
  have hC (i : Fin 9) := exists_uniform_bound_of_periodic_continuous
    (fun p z => tangentCurrentCoefficientVector (d p) z i)
    (tangentCurrentCoefficientVector_has_jets 1 d hx hy hd i).value
    (fun p => tangentCurrentCoefficientVector_periodic (d p) (hx p) (hy p) i)
  have hB (i : Fin 9) : ∃ B : ℝ≥0, ∀ p, LipschitzWith B
      (fun z => tangentCurrentCoefficientVector (d p) z i) := by
    let h := tangentCurrentCoefficientVector_has_jets 1 d hx hy hd i
    exact exists_uniform_lipschitzWith_of_smooth_periodic _ h.smooth
      (fun p => tangentCurrentCoefficientVector_periodic (d p) (hx p) (hy p) i)
      (h.continuous_mixed 1 0 (by decide)) (h.continuous_mixed 0 1 (by decide))
  choose C hC using hC
  choose B hB using hB
  refine ⟨Finset.univ.sup C, Finset.univ.sup B, ?_, ?_⟩
  · exact fun p i z => (hC i p z).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i)))
  · intro p i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((hB i p).dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) dist_nonneg)

end DufetelleMath.MathematicalFinance
