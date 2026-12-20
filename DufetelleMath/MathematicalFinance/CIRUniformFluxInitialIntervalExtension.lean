import Foundations.Analysis.InitialIntervalLpExtensionMap
import DufetelleMath.MathematicalFinance.CIRUniformFluxCenterRepresentatives

/-! Extend compatible CIR flux families by zero in time with their uniform norm. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate t T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool) (htT : t ≤ T)

local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "H[" j "]" => (Lp ℝ 2 μ[j] : Type)
local notation "F[" s "," j "]" => (Lp (H[j] × H[j]) 2 τ[s] : Type)
local notation "Y[" s "]" => cirUniformFluxDataFamily (T := s) hν hr heavy

/-- Extending each normalized flux pair by zero preserves the common center
identities and its uniform source norm. -/
theorem exists_cirUniformFluxDataFamily_initialIntervalExtension (u : Y[t]) :
    ∃ (v : Y[T]), ‖v‖ ≤ ‖u‖ ∧
      ∀ j : ℤ, v.val j = initialIntervalLpExtensionMap htT (u.val j) := by
  let e (j : ℤ) := initialIntervalLpExtensionMap htT (u.val j)
  have hB (j : ℤ) : ‖e j‖ ≤ ‖u‖ :=
    ((initialIntervalLpExtensionMap htT).norm_map (u.val j)).le.trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero u.val j)
  have hu := (mem_uniformCompatibleFamily_iff
    (cirBochnerFluxData_changeCenter (T := t) hν hr heavy) u.val).mp u.prop
  have hC (j k : ℤ) : cirBochnerFluxData_changeCenter (T := T) hν hr heavy j k (e j) = e k := by
    let P := cirEnergyPivot_changeCenter hν hr heavy j k
    let R : (H[j] × H[j]) →L[ℝ] (H[k] × H[k]) := P.prodMap P
    have hc : R.compLpL 2 τ[t] (u.val j) = u.val k := hu j k
    exact (initialIntervalLpExtensionMap_compLpL htT R (u.val j)).symm.trans
      (congrArg (initialIntervalLpExtensionMap htT) hc)
  exact exists_uniformCompatibleFamily_of_bound
    (cirBochnerFluxData_changeCenter (T := T) hν hr heavy) e (norm_nonneg u) hB hC

end DufetelleMath.MathematicalFinance
