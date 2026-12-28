/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeOnlyByWeight
import DufetelleMath.MathematicalFinance.CIRUniformVarianceDenominatorOfReference
import DufetelleMath.MathematicalFinance.CIRVariancePerturbationMomentConstant

/-! The reference-only contribution to the perturbed variance denominator. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "γ" => gammaMeasure ν rate
local notation "B" => (Lp ℝ ⊤ γ : Type)
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- The factor-only correction lifts to the uniform scalar space with the
same constant on every price band. -/
noncomputable def cirUniformVarianceDenominatorReference (e : C(Θ,B)) : U :=
  (exists_cirUniformScalarPriceTimeSpace_of_time_by_weight hT s
    (cirVariancePerturbationReferenceMomentTime hν hr e)).choose

/-- Its norm uses only the common price mass, the horizon and the variance path. -/
theorem norm_cirUniformVarianceDenominatorReference_le (e : C(Θ,B)) :
    ‖cirUniformVarianceDenominatorReference hν hr hT s e‖ ≤
      max 1 (Real.sqrt T)*(Real.sqrt cirUniformScalarPriceMass.toReal*‖cirVariancePerturbationReferenceMomentTime hν hr e‖) :=
  (exists_cirUniformScalarPriceTimeSpace_of_time_by_weight hT s
    (cirVariancePerturbationReferenceMomentTime hν hr e)).choose_spec.1

/-- At every center and date the physical reference trace equals the gamma correction. -/
theorem cirUniformVarianceDenominatorReference_ae (e : C(Θ,B)) (j : ℤ) (t : Θ) :
    (((cirUniformVarianceDenominatorReference hν hr hT s e).val j).val.1 t).val 0 =ᵐ[volume]
      fun _ => cirVariancePerturbationReferenceMomentTime hν hr e t :=
  (exists_cirUniformScalarPriceTimeSpace_of_time_by_weight hT s
    (cirVariancePerturbationReferenceMomentTime hν hr e)).choose_spec.2 j t

include hν hr in
/-- The factor-only variance perturbation and its two state terms assemble
in the uniform scalar space with their exact physical gamma trace. -/
theorem exists_cirUniformPhysicalVarianceDenominatorIncrement (base marked : U) (e : C(Θ,B)) :
    let C := Real.sqrt cirUniformScalarPriceMass.toReal
    ∃ K : U, ‖K‖ ≤ ‖base‖+‖marked‖+max (C*‖e‖) ((s+2 : ℝ)*(Real.sqrt T*(C*‖e‖))) ∧
      ∀ j t, ((K.val j).val.1 t).val 0 =ᵐ[volume] fun x =>
        ((base.val j).val.1 t).val 0 x+((marked.val j).val.1 t).val 0 x+
          (∫ y, (rate*y/ν)*e t y ∂γ) := by
  intro C
  let r := cirUniformVarianceDenominatorReference hν hr hT s e
  let f := cirVariancePerturbationReferenceMomentTime hν hr e
  let X := C*‖f‖
  have hX : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hR : ‖r‖ ≤ max X ((s+2 : ℝ)*(Real.sqrt T*X)) := by
    have h₀ : ‖r‖ ≤ max 1 (Real.sqrt T)*X := norm_cirUniformVarianceDenominatorReference_le hν hr hT s e
    refine h₀.trans ?_
    rw [max_mul_of_nonneg _ _ hX,one_mul]
    have hs : (1 : ℝ) ≤ s+2 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    exact max_le_max le_rfl (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) hX) hs)
  exact exists_cirUniformVarianceDenominatorIncrement_of_reference hν hr hT s base marked e r hR
    (cirUniformVarianceDenominatorReference_ae hν hr hT s e)

end DufetelleMath.MathematicalFinance
