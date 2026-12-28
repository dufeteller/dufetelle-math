/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra
import DufetelleMath.MathematicalFinance.CIRRelativePriceExpansion

/-! The two scalar multipliers in the nonlinear CIR fluxes. -/

open Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)

/-- Joint expansion in the market perturbation and the two moments, in the physical
uniform scalar algebra. Its two components represent R and its positive square root. -/
def HasCIRScalarRelativeExpansion : Prop :=
  @HasCIRRelativePriceExpansion U (Θ × ℝ)
    (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s))
    (@cirScalarPriceTimeAlgebraData T hT s hs) (completeSpace_cirUniformScalarPriceTimeSpace hT s)

/-- The first variation is h + p − k in the price multiplier and half of it in the
covariance multiplier. The nonlinear remainder obeys the two-point estimate. -/
theorem cirScalarPriceTimeAlgebra_relative_expansion :
    @HasCIRScalarRelativeExpansion T hT s hs :=
  @hasCIRRelativePriceExpansion U (Θ × ℝ)
    (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s))
    (@cirScalarPriceTimeAlgebraData T hT s hs) (completeSpace_cirUniformScalarPriceTimeSpace hT s)
    ⟨⟨⟨0,le_rfl,hT⟩,0⟩⟩

end DufetelleMath.MathematicalFinance
