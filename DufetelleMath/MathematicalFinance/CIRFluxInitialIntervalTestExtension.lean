/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalLpExtensionMap
import DufetelleMath.MathematicalFinance.CIRFluxWeightRestriction
import DufetelleMath.MathematicalFinance.CIRUniformFluxPriceSpace

/-! Initial-interval extension commutes with the physical flux tests. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate t T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool) (htT : t ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "Y[" s "]" => cirUniformFluxDataFamily (T := s) hν hr heavy

/-- Extending the family by zero in time extends its physical value test by zero. -/
theorem cirUniformFluxValueTest_initialIntervalExtension
    (u : Y[t]) (v : Y[T]) (h : ∀ j : ℤ, v.val j = initialIntervalLpExtensionMap htT (u.val j))
    (p : ℤ × Bool × cirInteriorTests) :
    cirUniformFluxValueTest (T := T) hν hr heavy p v =
      initialIntervalLpExtensionMap htT (cirUniformFluxValueTest (T := t) hν hr heavy p u) := by
  obtain ⟨j,b,φ⟩ := p
  have he : cirUniformFluxDataFamily_eval (T := T) hν hr heavy j v =
      initialIntervalLpExtensionMap htT (cirUniformFluxDataFamily_eval (T := t) hν hr heavy j u) := h j
  unfold cirUniformFluxValueTest
  simp only [ContinuousLinearMap.comp_apply,he]
  exact (initialIntervalLpExtensionMap_compLpL htT _ _).symm

/-- Extending the family by zero in time extends its weak price derivative test by zero. -/
theorem cirUniformFluxWeakDerivativeTest_initialIntervalExtension
    (u : Y[t]) (v : Y[T]) (h : ∀ j : ℤ, v.val j = initialIntervalLpExtensionMap htT (u.val j))
    (p : ℤ × Bool × cirInteriorTests) :
    cirUniformFluxWeakDerivativeTest (T := T) hν hr heavy p v =
      initialIntervalLpExtensionMap htT (cirUniformFluxWeakDerivativeTest (T := t) hν hr heavy p u) := by
  obtain ⟨j,b,φ⟩ := p
  have he : cirUniformFluxDataFamily_eval (T := T) hν hr heavy j v =
      initialIntervalLpExtensionMap htT (cirUniformFluxDataFamily_eval (T := t) hν hr heavy j u) := h j
  unfold cirUniformFluxWeakDerivativeTest
  simp only [ContinuousLinearMap.comp_apply,he]
  exact (initialIntervalLpExtensionMap_compLpL htT _ _).symm

/-- Heavy-to-light weight restriction commutes with the zero time extension. -/
theorem cirBochnerFluxData_initialIntervalExtension_restrictHeavy {ν rate t T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (htT : t ≤ T) (j : ℝ)
    (u : Lp (Lp ℝ 2 (cirEnergyMeasure ν rate j true) × Lp ℝ 2 (cirEnergyMeasure ν rate j true))
      2 (volume.restrict (Ioc 0 t))) :
    cirBochnerFluxData_restrictHeavy (T := T) hν hr j (initialIntervalLpExtensionMap htT u) =
      initialIntervalLpExtensionMap htT (cirBochnerFluxData_restrictHeavy (T := t) hν hr j u) := by
  unfold cirBochnerFluxData_restrictHeavy
  exact (initialIntervalLpExtensionMap_compLpL htT _ u).symm

end DufetelleMath.MathematicalFinance
