/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeCoordinates
import Foundations.Analysis.UniformCommonObservations
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePackaged

/-! Closed compatibility of scalar time jets at a common price weight. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "w" => cirScalarPriceWeight
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ w j)
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "J[" j "]" => weightedScalarPriceTimeJet (hw j) (hp j) hT s

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

private theorem scalarPriceValue_representative (j : ℤ) (u : J[j]) (t : Θ) :
    cirScalarPriceValueAtReference hT s j u t =ᵐ[volume] (u.val.1 t).val 0 := by
  have he : cirScalarPriceValueAtReference hT s j u t =
      cirScalarPricePivot_changeCenter j 0 ((u.val.1 t).val 0) :=
    cirScalarPriceValueAtReference_apply hT s j u t
  have h : cirScalarPriceValueAtReference hT s j u t =ᵐ[volume]
      cirScalarPricePivot_changeCenter j 0 ((u.val.1 t).val 0) :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : H[0] => z x) he
  exact h.trans (cirScalarPricePivot_changeCenter_ae j 0 ((u.val.1 t).val 0))

/-- The order-zero time traces represent the same physical field at every center. -/
theorem cirUniformScalarPriceTimeSpace_value_ae (U : cirUniformScalarPriceTimeSpace hT s)
    (j k : ℤ) (t : Θ) : ((U.val j).val.1 t).val 0 =ᵐ[volume] ((U.val k).val.1 t).val 0 := by
  let A (i : ℤ) := cirScalarPriceValueAtReference hT s i
  have he : ∀ i, A i (U.val i) = A 0 (U.val 0) :=
    cirUniformScalarPriceTimeSpace_commonObservation hT s U
  have h₀ : A j (U.val j) t = A k (U.val k) t :=
    congrArg (fun p : C(Θ,H[0]) => p t) ((he j).trans (he k).symm)
  have h : A j (U.val j) t =ᵐ[volume] A k (U.val k) t :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : H[0] => z x) h₀
  exact (scalarPriceValue_representative hT s j (U.val j) t).symm.trans
    (h.trans (scalarPriceValue_representative hT s k (U.val k) t))

private theorem scalarPriceObservation_initialAgreement (u : ∀ j : ℤ, J[j])
    (he : ∀ j k t, ((u j).val.1 t).val 0 =ᵐ[volume] ((u k).val.1 t).val 0) (j : ℤ) :
    cirScalarPriceValueAtReference hT s j (u j) = cirScalarPriceValueAtReference hT s 0 (u 0) := by
  let A (i : ℤ) := cirScalarPriceValueAtReference hT s i
  apply ContinuousMap.ext
  intro t
  have hj : A j (u j) t =ᵐ[volume] ((u j).val.1 t).val 0 := scalarPriceValue_representative hT s j (u j) t
  have h₀ : A 0 (u 0) t =ᵐ[volume] ((u 0).val.1 t).val 0 := scalarPriceValue_representative hT s 0 (u 0) t
  have hAC : μ[0] ≪ volume := withDensity_absolutelyContinuous _ _
  exact Lp.ext (hAC.ae_eq (hj.trans ((he j 0 t).trans h₀.symm)))

set_option linter.defProp false in
/-- Coordinatewise agreement of the physical order-zero traces suffices
to assemble a uniformly bounded family. -/
noncomputable def exists_cirUniformScalarPriceTimeSpace_of_bound (u : ∀ j : ℤ, J[j]) {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ j, ‖u j‖ ≤ B) (he : ∀ j k t, ((u j).val.1 t).val 0 =ᵐ[volume] ((u k).val.1 t).val 0) :=
  exists_cirUniformScalarPriceTimeSpace_of_observations hT s u hB hn
    (scalarPriceObservation_initialAgreement hT s u he)

end DufetelleMath.MathematicalFinance
