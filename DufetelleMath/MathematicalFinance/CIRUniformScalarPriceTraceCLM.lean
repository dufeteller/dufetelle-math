/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePackaged

/-! Read any fixed-date derivative of the compatible scalar family linearly. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.Analysis

/-- Evaluate a single factor of a submodule of uniformly bounded families. -/
noncomputable def uniformFamilyEval {ι : Type*} {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (P : Submodule ℝ (lp E ⊤)) (j : ι) : P →L[ℝ] E j :=
  (lp.evalCLM ℝ E ⊤ j).comp P.subtypeL

/-- Read the first continuous coordinate of a graph submodule at a fixed point. -/
noncomputable def continuousGraphEval {Θ E F : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Submodule ℝ (C(Θ,E) × F)) (t : Θ) : P →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ t).comp ((ContinuousLinearMap.fst ℝ C(Θ,E) F).comp P.subtypeL)

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "J[" j "]" => weightedScalarPriceTimeJet (continuous_cirScalarPriceWeight j) (cirScalarPriceWeight_pos j) hT s

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- A fixed center, date and price derivative form a bounded observation. -/
noncomputable def cirUniformScalarPriceTraceCLM (j : ℤ) (t : Θ) (i : Fin (s+1)) :=
  (weightedScalarPriceJet_coordinate (continuous_cirScalarPriceWeight j) (cirScalarPriceWeight_pos j) s i).comp
    ((continuousGraphEval (J[j]) t).comp
      (@uniformFamilyEval ℤ (fun j => (J[j] : Type)) (scalarPriceTimeGroup hT s)
        (scalarPriceTimeSpace hT s) (cirUniformScalarPriceTimeSpace hT s) j))

end DufetelleMath.MathematicalFinance
