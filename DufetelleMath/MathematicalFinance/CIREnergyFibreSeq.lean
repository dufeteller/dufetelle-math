/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootNorm
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetFibreCenter
import DufetelleMath.MathematicalFinance.CIRTwoWeightFibreProduct

/-! The physical energy norm gives all local square-time fibre coordinates. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "Y[" n "]" => cirWeakEnergyJet hν hr hT heavy n
local notation "J" => cirWeakEnergyJetSquareRootFibre hν hr hT heavy

/-- The extra horizontal derivative and the undifferentiated Hardy observation
share this uniform operator bound. -/
noncomputable def cirEnergyFibreBound (ν rate : ℝ) (heavy : Bool) :=
  max (Real.sqrt (2*(if heavy then ν+1 else ν)/rate + 4/rate^2)) (Real.sqrt (ν/rate))

/-- The fibre associated to the physical energy jet at each center, extended
by zero beyond the extra distributional derivative. -/
noncomputable def cirEnergyFibreSeq (s : ℕ) (u : Y[s]) := cirFibreJetSeq (n := s+1) (J s u)

/-- Distributional, square-time and compatibility bounds for the original
physical jet, including the additional derivative provided by horizontal energy. -/
theorem isCIRFibreJet_of_energy (s : ℕ) (u : Y[s]) :
    IsCIRFibreJet (cirEnergyFibreSeq hν hr hT heavy s u) (s+1)
      (cirEnergyFibreBound ν rate heavy * cirEnergyJetNorm hν hr hT heavy s u) :=
  isCIRFibreJet_of_fin (n := s+1) (J s u)
    (norm_cirWeakEnergyJetSquareRootFibre_le hν hr hT heavy s u)
    (cirWeakEnergyJetSquareRootFibre_center_ae hν hr hT heavy s u)
    (cirWeakEnergyJetSquareRootFibre_weakTests hν hr hT heavy s u)

end DufetelleMath.MathematicalFinance
