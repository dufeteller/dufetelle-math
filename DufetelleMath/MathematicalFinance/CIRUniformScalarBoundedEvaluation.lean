/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeUnit
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTraceAdd
import Mathlib.Topology.Instances.RealVectorSpace

/-! Physical continuous representatives and faithful linear evaluation for the CIR scalar time space. -/

open Filter MeasureTheory Set
open scoped ENNReal Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable section

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "B" => BoundedContinuousFunction ℝ ℝ
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

local notation "E" => (lp (fun j : ℤ => (weightedScalarPriceTimeJet (hw j) (hp j) hT s : Type)) ⊤ : Type)

local instance scalarUniformAmbientTower : IsScalarTower ℝ ℝ E where
  smul_assoc a b x := mul_smul a b x

noncomputable local instance scalarUniformGroup : NormedAddCommGroup U :=
  (cirUniformScalarPriceTimeSpace hT s).normedAddCommGroup

noncomputable local instance scalarUniformNormedSpace : NormedSpace ℝ U :=
  (cirUniformScalarPriceTimeSpace hT s).normedSpace

noncomputable local instance scalarUniformModule : Module ℝ U :=
  (cirUniformScalarPriceTimeSpace hT s).module

private def boundedRealEvaluation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (hAdd : ∀ u v, f (u+v) = f u+f v) (K : ℝ)
    (hBound : ∀ u, ‖f u‖ ≤ K*‖u‖) : X →L[ℝ] ℝ := by
  have hz : f 0 = 0 := by
    have he := hAdd 0 0
    rw [zero_add] at he
    linarith
  let eval : X →+ ℝ := { toFun := f, map_zero' := hz, map_add' := hAdd }
  exact eval.toRealLinearMap (AddMonoidHomClass.continuous_of_bound eval K hBound)

def scalarPriceRepresentative (u : U) : Θ → B :=
  (exists_cirUniformScalarPriceTimeSpace_multiplier hT s u ⟨0,by omega⟩).choose

theorem scalarPriceRepresentative_ae (u : U) (j : ℤ) (t : Θ) :
    scalarPriceRepresentative hT hs u t =ᵐ[volume] ((u.val j).val.1 t).val 0 :=
  (exists_cirUniformScalarPriceTimeSpace_multiplier hT s u ⟨0,by omega⟩).choose_spec.2.2 j t

theorem scalarPriceRepresentative_eq_of_ae (u : U) (t : Θ) {f : ℝ → ℝ} (hf : Continuous f)
    (he : f =ᵐ[volume] ((u.val 0).val.1 t).val 0) : (scalarPriceRepresentative hT hs u t : ℝ → ℝ) = f :=
  (((scalarPriceRepresentative hT hs u t).continuous).ae_eq_iff_eq volume hf).mp
    ((scalarPriceRepresentative_ae hT hs u 0 t).trans he.symm)

private theorem scalarPriceRepresentative_injective : Function.Injective (scalarPriceRepresentative hT hs) := by
  intro u v he
  apply Subtype.ext
  apply lp.ext
  funext j
  apply weightedScalarPriceTimeJet_trace_injective (hw j) (hp j) hT s
  apply ContinuousMap.ext
  intro t
  apply weightedScalarPriceJet_value_injective (hw j) (hp j) s
  apply Lp.ext
  have ht := congrFun he t
  have hEq : scalarPriceRepresentative hT hs u t =ᵐ[volume] scalarPriceRepresentative hT hs v t :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun a : B => a x) ht
  have ha : μ[j] ≪ volume := withDensity_absolutelyContinuous _ _
  exact ha.ae_eq ((scalarPriceRepresentative_ae hT hs u j t).symm.trans
    (hEq.trans (scalarPriceRepresentative_ae hT hs v j t)))

private theorem scalarPriceRepresentative_add (u v : U) (t : Θ) :
    (scalarPriceRepresentative hT hs (u+v) t : ℝ → ℝ) =
      fun x => scalarPriceRepresentative hT hs u t x+scalarPriceRepresentative hT hs v t x := by
  apply scalarPriceRepresentative_eq_of_ae hT hs (u+v) t
    ((scalarPriceRepresentative hT hs u t).continuous.add (scalarPriceRepresentative hT hs v t).continuous)
  have hAdd := cirUniformScalarPriceTimeSpace_add_ae hT s u v 0 t
  exact ((scalarPriceRepresentative_ae hT hs u 0 t).add
    (scalarPriceRepresentative_ae hT hs v 0 t)).trans hAdd.symm

/-- Spatial evaluation is a bounded real linear functional at each date. -/
def scalarPriceEvalAt (tx : Θ × ℝ) : U →L[ℝ] ℝ :=
  @boundedRealEvaluation U (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s))
    (fun u : U => scalarPriceRepresentative hT hs u tx.1 tx.2)
    (fun u v => congrFun (scalarPriceRepresentative_add hT hs u v tx.1) tx.2)
    (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹) (fun u =>
      ((scalarPriceRepresentative hT hs u tx.1).norm_coe_le_norm tx.2).trans
        ((exists_cirUniformScalarPriceTimeSpace_multiplier hT s u ⟨0,by omega⟩).choose_spec.1 tx.1))

private def boundedRealEvaluationFamily {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (maps : A → X →L[ℝ] ℝ) : X →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun a => (maps a).toLinearMap

/-- The uniform scalar space embeds linearly into the pointwise price profiles. -/
def scalarPriceEval : U →ₗ[ℝ] (Θ × ℝ → ℝ) :=
  @boundedRealEvaluationFamily U (Θ × ℝ) (scalarUniformGroup hT (s := s))
    (scalarUniformNormedSpace hT (s := s)) (scalarPriceEvalAt hT hs)

theorem scalarPriceEval_injective : Function.Injective (scalarPriceEval hT hs) := by
  intro u v he
  apply scalarPriceRepresentative_injective hT hs
  funext t
  apply BoundedContinuousFunction.ext
  intro x
  exact congrFun he (t,x)

end
end DufetelleMath.MathematicalFinance
