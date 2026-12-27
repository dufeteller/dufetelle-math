/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTraceAdd
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceMass
import DufetelleMath.MathematicalFinance.CIRVariancePerturbationMomentConstant

/-! Assemble the three scalar corrections to the perturbed variance denominator. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "γ" => gammaMeasure ν rate
local notation "B" => (Lp ℝ ⊤ γ : Type)
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- The reference, linear state and variance-marked state contributions form
a single denominator increment in the uniform scalar price space. -/
theorem exists_cirUniformVarianceDenominatorIncrement_of_reference (base marked : U) (e : C(Θ,B))
    (reference : U) (hNorm : ‖reference‖ ≤ max (Real.sqrt cirUniformScalarPriceMass.toReal*‖cirVariancePerturbationReferenceMomentTime hν hr e‖)
      ((s+2 : ℝ)*(Real.sqrt T*(Real.sqrt cirUniformScalarPriceMass.toReal*‖cirVariancePerturbationReferenceMomentTime hν hr e‖))))
    (hRep : ∀ j t, ((reference.val j).val.1 t).val 0 =ᵐ[volume] fun _ => cirVariancePerturbationReferenceMomentTime hν hr e t) :
    let C := Real.sqrt cirUniformScalarPriceMass.toReal
    ∃ K : U, ‖K‖ ≤ ‖base‖+‖marked‖+
        max (C*‖e‖) ((s+2 : ℝ)*(Real.sqrt T*(C*‖e‖))) ∧
      ∀ j t, ((K.val j).val.1 t).val 0 =ᵐ[volume] fun x =>
        ((base.val j).val.1 t).val 0 x+((marked.val j).val.1 t).val 0 x+
          (∫ y, (rate*y/ν)*e t y ∂γ) := by
  intro C
  let f := cirVariancePerturbationReferenceMomentTime hν hr e
  have hf : ‖f‖ ≤ ‖e‖ := norm_cirVariancePerturbationReferenceMomentTime_le hν hr e
  let K := (base+marked)+reference
  have hBound : C*‖f‖ ≤ C*‖e‖ := mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)
  have hRef : ‖reference‖ ≤ max (C*‖e‖) ((s+2 : ℝ)*(Real.sqrt T*(C*‖e‖))) :=
    hNorm.trans (max_le_max hBound (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)) (by positivity)))
  have hSum : ‖K‖ ≤ ‖base‖+‖marked‖+
      max (C*‖e‖) ((s+2 : ℝ)*(Real.sqrt T*(C*‖e‖))) :=
    (norm_add_le (base+marked) reference).trans (add_le_add (norm_add_le base marked) hRef)
  refine ⟨K,hSum,fun j t => ?_⟩
  have hRefRep : ((reference.val j).val.1 t).val 0 =ᵐ[volume]
      (fun _ => ∫ y, (rate*y/ν)*e t y ∂γ) :=
    (hRep j t).trans (ae_of_all (volume : Measure ℝ) fun _ =>
      cirVariancePerturbationReferenceMoment_apply hν hr (e t))
  exact (cirUniformScalarPriceTimeSpace_add_ae hT s (base+marked) reference j t).trans
    ((cirUniformScalarPriceTimeSpace_add_ae hT s base marked j t).add hRefRep)

end DufetelleMath.MathematicalFinance
