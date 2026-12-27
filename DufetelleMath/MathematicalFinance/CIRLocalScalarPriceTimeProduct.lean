/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeRepresentatives
import Foundations.Analysis.UniformLocalPriceTimeProduct

/-! Multiplication stays in the compatible uniform scalar CIR price space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ}
local notation "U[" n "]" => cirUniformScalarPriceTimeSpace hT n
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- Uniform norm of the compatible scalar jet. -/
noncomputable def cirScalarTimeJetNorm (z : U[s]) : ℝ := ‖z‖

private theorem scalarJetBound (z : U[s]) (j : ℤ) :
    ‖z.val j‖ ≤ cirScalarTimeJetNorm (s := s) hT z :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero z.val j

private theorem scalarJetNonneg (z : U[s]) : 0 ≤ cirScalarTimeJetNorm (s := s) hT z :=
  (norm_nonneg (z.val 0)).trans (scalarJetBound (s := s) hT z 0)

/-- Enlarge the common multiplier budget to cover the local trace norm. -/
noncomputable def cirUniformScalarPriceMultiplierBudget : ℝ :=
  max 1 (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

/-- The order-dependent multiplier constant for the mixed-norm product. -/
noncomputable def cirUniformScalarPriceProductBudget (s : ℕ) : ℝ :=
  (s+2 : ℝ)*(2 : ℝ)^(s+1)*cirUniformScalarPriceMultiplierBudget^2

/-- Physical pointwise product at one center with an order-dependent uniform budget. -/
def HasCIRUniformScalarLocalPriceProduct (u v : U[s]) (j : ℤ) : Prop :=
    ∃ z : weightedScalarPriceTimeJet (hw j) (hp j) hT s,
      ‖z‖ ≤ cirUniformScalarPriceProductBudget s*(cirScalarTimeJetNorm (s := s) hT u)*(cirScalarTimeJetNorm (s := s) hT v) ∧
      ∀ t, ((z.val.1 t).val 0 : ℝ → ℝ) =ᵐ[volume]
        fun x => ((u.val j).val.1 t).val 0 x*((v.val j).val.1 t).val 0 x

/-- Existence of products at every center with a common constant. -/
def CIRLocalPriceTimeProducts (s : ℕ) : Prop :=
  ∀ (u v : U[s]) (j : ℤ), HasCIRUniformScalarLocalPriceProduct (s := s) hT u v j

/-- The two local traces give a mixed jet with the required uniform bound. -/
theorem exists_cirUniformScalarLocalPriceProduct (hs : 2 ≤ s) :
    CIRLocalPriceTimeProducts hT s := by
  intro u v j
  let K := 2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹
  have reps (z : U[s]) :
      HasUniformLowerPriceRepresentatives (s := s) hT cirScalarPriceWeight hw hp
        (fun j => z.val j) (K*cirScalarTimeJetNorm (s := s) hT z) :=
    exists_cirUniformScalarPriceTimeSpace_multiplier hT s z
  exact @exists_uniformLocalPriceTimeJet_mul T hT s cirScalarPriceWeight hw hp hs
    (fun k => u.val k) (fun k => v.val k) (cirScalarTimeJetNorm (s := s) hT u) (cirScalarTimeJetNorm (s := s) hT v) K
    (scalarJetNonneg (s := s) hT u)
    (scalarJetNonneg (s := s) hT v)
    (scalarJetBound (s := s) hT u) (scalarJetBound (s := s) hT v) (reps u) (reps v) j

end DufetelleMath.MathematicalFinance
