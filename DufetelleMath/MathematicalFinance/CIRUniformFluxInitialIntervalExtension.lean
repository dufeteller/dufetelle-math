/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalLpExtensionMap
import DufetelleMath.MathematicalFinance.CIRUniformFluxCenterRepresentatives
import Foundations.Analysis.UniformCompatibleFamilyMap

/-! Lift zero time extension to bounded linear maps on all normalized flux jets. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate t T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool) (htT : t ≤ T)

local notation "H[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "F[" s "," j "]" => (Lp (H[j] × H[j]) 2 (volume.restrict (Ioc 0 s)) : Type)
local notation "K[" s "]" => cirUniformFluxDataFamily (T := s) hν hr heavy

/-- Initial extension by zero is linear on the uniformly local family of fluxes. -/
noncomputable def cirUniformFluxDataFamily_initialIntervalExtensionMap : K[t] →L[ℝ] K[T] :=
  uniformCompatibleFamilyMap
    (fun j : ℤ => (initialIntervalLpExtensionMap (E := H[j] × H[j]) htT).toContinuousLinearMap) zero_le_one
    (fun j => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u : F[t,j] =>
      ((initialIntervalLpExtensionMap htT).norm_map u).le.trans_eq (one_mul _).symm)
    (P := cirBochnerFluxData_changeCenter (T := t) hν hr heavy)
    (P' := cirBochnerFluxData_changeCenter (T := T) hν hr heavy)
    (fun j k u => by
      let P := cirEnergyPivot_changeCenter hν hr heavy j k
      let R : (H[j] × H[j]) →L[ℝ] (H[k] × H[k]) := P.prodMap P
      exact (initialIntervalLpExtensionMap_compLpL htT R u).symm)

/-- The extension at a given localization center is ordinary Bochner extension. -/
theorem cirUniformFluxDataFamily_initialIntervalExtensionMap_apply (u : K[t]) (j : ℤ) :
    (cirUniformFluxDataFamily_initialIntervalExtensionMap hν hr heavy htT u).val j =
      initialIntervalLpExtensionMap htT (u.val j) := rfl

/-- Extension by zero does not increase the norm of the compatible flux family. -/
theorem norm_cirUniformFluxDataFamily_initialIntervalExtensionMap_le :
    ‖cirUniformFluxDataFamily_initialIntervalExtensionMap hν hr heavy htT‖ ≤ 1 :=
  norm_uniformCompatibleFamilyMap_le _ _ _ _

/-- Extending each normalized flux pair by zero preserves the common center
identities and its uniform source norm. -/
theorem exists_cirUniformFluxDataFamily_initialIntervalExtension (u : K[t]) :
    ∃ (v : K[T]), ‖v‖ ≤ ‖u‖ ∧
      ∀ j : ℤ, v.val j = initialIntervalLpExtensionMap htT (u.val j) := by
  let E := cirUniformFluxDataFamily_initialIntervalExtensionMap hν hr heavy htT
  refine ⟨E u, ?_, cirUniformFluxDataFamily_initialIntervalExtensionMap_apply hν hr heavy htT u⟩
  exact (E.le_of_opNorm_le (norm_cirUniformFluxDataFamily_initialIntervalExtensionMap_le hν hr heavy htT) u).trans_eq (one_mul _)

end DufetelleMath.MathematicalFinance
