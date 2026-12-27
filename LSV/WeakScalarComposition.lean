/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ClosedWeakRootChain
import Mathlib.Analysis.Calculus.MeanValue
import Foundations.Analysis.WeakScalarComposition

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

-- Keep the historical continuous scalar action in these public signatures.
attribute [local instance 2000] IsModuleTopology.toContinuousSMul

theorem weak_scalar_composition
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f')
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, |f' s| ≤ C) :
    ∀ φ : smoothCompactTests, (∫ z, (f' (p z)*D z)*φ z) =
      -(∫ z, f (p z)*smoothTestDerivative v φ z) :=
  weak_scalar_composition_on_plane p D hp hD v hweak f f' hf hfc C hC hb

theorem scalar_derivative_lipschitz (f f' : ℝ → ℝ) (C : ℝ)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, |f' s| ≤ C) (s t : ℝ) :
    |f s-f t| ≤ C*|s-t| :=
  scalar_lipschitz_of_bounded_derivative f f' C hf hb s t

theorem smooth_scalar_composition_identity
    (p : (ℝ × ℝ) → ℝ) (hp : ContDiff ℝ ∞ p)
    (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (hfc : Continuous f')
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    (∫ z, (f' (p z)*fderiv ℝ p z v)*φ z) =
      -(∫ z, f (p z)*smoothTestDerivative v φ z) :=
  smooth_scalar_composition_integration_by_parts p hp f f' hf hfc v φ

end
end LSV
