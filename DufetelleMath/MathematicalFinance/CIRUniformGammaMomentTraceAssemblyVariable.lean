/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePackaged
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePhysicalAgreement
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! Assembly of compatible gamma moment traces over all price bands. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "H[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "W[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "J[" j "]" => weightedScalarPriceTimeJet (continuous_cirScalarPriceWeight j) (cirScalarPriceWeight_pos j) hT s

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- Local gamma moment jets whose base pivots agree across centers assemble into a single uniform scalar jet. -/
theorem exists_cirUniformVariableGammaMomentTraceAssembly (ψ : Θ → ℝ → ℝ)
    (hψ : ∀ t, MemLp (ψ t) 2 (gammaMeasure ν rate))
    (v : ∀ j : ℤ, Θ → H[j])
    (hPivot : ∀ (j k : ℤ) (t : Θ), cirEnergyPivot_changeCenter (zero_lt_one.trans hν) hr heavy j k (v j t) = v k t)
    (m : ∀ j : ℤ, J[j]) {K : ℝ} (hK : 0 ≤ K) (hNorm : ∀ j, ‖m j‖ ≤ K)
    (hValue : ∀ j t, ((m j).val.1 t).val 0 = cirPivotFactorPairing hν hr (j : ℝ) heavy (hψ t) (v j t)) :
    ∃ U : cirUniformScalarPriceTimeSpace hT s, ‖U‖ ≤ K ∧ ∀ j : ℤ, U.val j = m j := by
  have hAgree (j k : ℤ) (t : Θ) : ((m j).val.1 t).val 0 =ᵐ[volume] ((m k).val.1 t).val 0 := by
    have hj : ((m j).val.1 t).val 0 =ᵐ[volume] cirPivotFactorPairing hν hr (j : ℝ) heavy (hψ t) (v j t) :=
      ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : W[j] => z x) (hValue j t)
    have hk : ((m k).val.1 t).val 0 =ᵐ[volume] cirPivotFactorPairing hν hr (k : ℝ) heavy (hψ t) (v k t) :=
      ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : W[k] => z x) (hValue k t)
    have he := cirPivotFactorPairing_changeCenter_of_eq_ae hν hr heavy j k (hψ t) (v j t) (v k t) (hPivot j k t)
    exact hj.trans (he.symm.trans hk.symm)
  exact exists_cirUniformScalarPriceTimeSpace_of_bound hT s m hK hNorm hAgree



end DufetelleMath.MathematicalFinance
