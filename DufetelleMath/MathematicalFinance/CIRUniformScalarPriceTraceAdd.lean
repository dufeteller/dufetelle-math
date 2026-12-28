/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTraceCLM

/-! Addition of physical representatives for the uniform scalar price space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- The trace of the sum is the sum of the physical representatives at every center and date. -/
theorem cirUniformScalarPriceTimeSpace_add_ae (u v : U) (j : ℤ) (t : Θ) :
    (((u+v).val j).val.1 t).val 0 =ᵐ[volume]
      fun x => ((u.val j).val.1 t).val 0 x+((v.val j).val.1 t).val 0 x := by
  let E := cirUniformScalarPriceTraceCLM hT s j t 0
  let a : Lp ℝ 2 (μ[j]) := E u
  let b : Lp ℝ 2 (μ[j]) := E v
  have he : E (u+v) = a+b := E.map_add u v
  have hPoint : E (u+v) =ᵐ[volume] (a+b : Lp ℝ 2 (μ[j])) :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : Lp ℝ 2 (μ[j]) => z x) he
  have hAC : volume ≪ μ[j] :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j x)).ne')
  exact hPoint.trans (hAC.ae_eq (Lp.coeFn_add a b))

end DufetelleMath.MathematicalFinance
