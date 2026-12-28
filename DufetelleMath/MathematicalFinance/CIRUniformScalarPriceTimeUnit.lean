/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeRepresentatives
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceConstantNorm

/-! Spatial constants belong to the same uniform scalar price space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace cirScalarPriceWeight_finite

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "J[" j "]" => weightedScalarPriceTimeJet (continuous_cirScalarPriceWeight j) (cirScalarPriceWeight_pos j) hT s

/-- A constant has a uniform mixed price norm with the elementary square-time factor. -/
theorem exists_cirUniformScalarPriceTimeSpace_constant (c : ℝ) :
    ∃ z : cirUniformScalarPriceTimeSpace hT s,
      ‖z‖ ≤ max 1 (Real.sqrt T)*(‖c‖*Real.sqrt cirUniformScalarPriceMass.toReal) ∧
      ∀ j t, ((z.val j).val.1 t).val 0 =ᵐ[volume] fun _ => c := by
  let u (j : ℤ) : J[j] := weightedScalarPriceTimeJet_constant
    (continuous_cirScalarPriceWeight j) (cirScalarPriceWeight_pos j) hT s c
  have hRep (j : ℤ) (t : Θ) : ((u j).val.1 t).val 0 =ᵐ[volume] fun _ => c :=
    weightedScalarPriceTimeJet_constant_ae (continuous_cirScalarPriceWeight j) (cirScalarPriceWeight_pos j) hT s c t
  have hN (j : ℤ) : ‖u j‖ ≤ max 1 (Real.sqrt T)*(‖c‖*Real.sqrt cirUniformScalarPriceMass.toReal) :=
    norm_cirScalarPriceTimeJet_constant_le hT s j c
  have h := exists_cirUniformScalarPriceTimeSpace_of_bound hT s u ((norm_nonneg (u 0)).trans (hN 0))
    hN (fun j k t => (hRep j t).trans (hRep k t).symm)
  refine ⟨h.choose,h.choose_spec.1,fun j t => ?_⟩
  have he : ((h.choose.val j).val.1 t).val 0 = ((u j).val.1 t).val 0 :=
    congrArg (fun x : J[j] => (x.val.1 t).val 0) (h.choose_spec.2 j)
  have hSame : ((h.choose.val j).val.1 t).val 0 =ᵐ[volume] ((u j).val.1 t).val 0 :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun y : Lp ℝ 2 (μ[j]) => y x) he
  exact hSame.trans (hRep j t)

end DufetelleMath.MathematicalFinance
