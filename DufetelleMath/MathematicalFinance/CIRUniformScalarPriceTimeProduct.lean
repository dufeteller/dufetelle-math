/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalScalarPriceTimeProduct
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePhysicalAgreement

/-! Multiplication stays in the compatible uniform scalar CIR price space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "U[" n "]" => cirUniformScalarPriceTimeSpace hT n
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

/-- Product bound in the original, unscaled scalar norm. -/
noncomputable def cirUniformScalarPriceProductBound (u v : U[s]) : ℝ :=
  cirUniformScalarPriceProductBudget s*‖u‖*‖v‖

/-- The order-zero trace and mixed norm required of a product in the uniform price space. -/
def HasCIRUniformPriceProduct (u v : U[s]) : Prop :=
    ∃ z : U[s], ‖z‖ ≤ cirUniformScalarPriceProductBound (s := s) hT u v ∧
      ∀ j t, ((z.val j).val.1 t).val 0 =ᵐ[volume]
        fun x => ((u.val j).val.1 t).val 0 x*((v.val j).val.1 t).val 0 x

/-- Closure of the uniform price space under pointwise multiplication. -/
def CIRUniformPriceTimeProducts (s : ℕ) : Prop :=
  ∀ (u v : U[s]), HasCIRUniformPriceProduct (s := s) hT u v

/-- The product is compatible across centers with a bound independent of the horizon. -/
theorem exists_cirUniformScalarPriceTimeSpace_mul (hs : 2 ≤ s) :
    CIRUniformPriceTimeProducts hT s := by
  intro u v
  have h (j : ℤ) : ∃ z : weightedScalarPriceTimeJet (hw j) (hp j) hT s,
      ‖z‖ ≤ cirUniformScalarPriceProductBound (s := s) hT u v ∧
      ∀ t, ((z.val.1 t).val 0 : ℝ → ℝ) =ᵐ[volume]
        fun x => ((u.val j).val.1 t).val 0 x*((v.val j).val.1 t).val 0 x :=
    exists_cirUniformScalarLocalPriceProduct hT hs u v j
  let z (j : ℤ) := (h j).choose
  have hNorm (j : ℤ) : ‖z j‖ ≤ cirUniformScalarPriceProductBound (s := s) hT u v := (h j).choose_spec.1
  have hRep (j : ℤ) (t : Θ) : ((z j).val.1 t).val 0 =ᵐ[volume]
      fun x => ((u.val j).val.1 t).val 0 x*((v.val j).val.1 t).val 0 x :=
    (h j).choose_spec.2 t
  have hMatch (j k : ℤ) (t : Θ) : ((z j).val.1 t).val 0 =ᵐ[volume] ((z k).val.1 t).val 0 :=
    (hRep j t).trans (((cirUniformScalarPriceTimeSpace_value_ae hT s u j k t).mul
      (cirUniformScalarPriceTimeSpace_value_ae hT s v j k t)).trans (hRep k t).symm)
  have head := exists_cirUniformScalarPriceTimeSpace_of_bound hT s z
    ((norm_nonneg (z 0)).trans (hNorm 0)) hNorm hMatch
  refine ⟨head.choose,head.choose_spec.1,fun j t => ?_⟩
  have he : ((head.choose.val j).val.1 t).val 0 = ((z j).val.1 t).val 0 :=
    congrArg (fun x : weightedScalarPriceTimeJet (hw j) (hp j) hT s => (x.val.1 t).val 0) (head.choose_spec.2 j)
  have hSame : ((head.choose.val j).val.1 t).val 0 =ᵐ[volume] ((z j).val.1 t).val 0 :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun y : Lp ℝ 2 (μ[j]) => y x) he
  exact hSame.trans (hRep j t)

end DufetelleMath.MathematicalFinance
