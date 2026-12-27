/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootGammaFibre
import DufetelleMath.MathematicalFinance.CIRFixedFibreJet
import DufetelleMath.MathematicalFinance.CIRFibreJetLinear
import DufetelleMath.MathematicalFinance.CIRFibreJetPairLinear
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The two-weight section jets of √y times a pure scalar multiplier. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)

private theorem localScalarJet_le (z : cirUniformScalarPriceTimeSpace hT s) (j : ℤ) :
    ‖z.val j‖ ≤ cirScalarTimeJetNorm (s := s) hT z :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero z.val j

variable (z : cirScalarBochnerJetDomain hT s)
local notation "N" => cirScalarTimeJetNorm (s := s) hT z
local notation "U" => cirScalarBochnerJet hT s z

/-- All square-time coordinates of the uniform scalar jet have the original budget. -/
theorem norm_cirScalarBochnerJet_le (i : ℤ) (d : ℕ) (hd : d ≤ s+1) : ‖U i d‖ ≤ N := by
  have H := norm_weightedScalarPriceTimeJet_bochner_le (continuous_cirScalarPriceWeight i)
    (cirScalarPriceWeight_pos i) hT s (z.val i) ⟨d,Nat.lt_succ_of_le hd⟩
  exact (congrArg norm (cirScalarBochnerJet_apply hT s z i hd)).trans_le
    (H.trans (localScalarJet_le hT s z i))

/-- Multiplication by a fixed factor vector preserves the entire price chain. -/
theorem isCIRFibreJet_fixedScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E) :
    IsCIRFibreJet (cirFixedFibreJet e U) (s+1) (‖e‖ * N) :=
  isCIRFibreJet_fixed e (norm_cirScalarBochnerJet_le hT s z)
    (cirScalarBochnerJet_ae hT s z) (cirScalarBochnerJet_weakTest hT s z)

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "R" => cirFactorFibreRestrictHeavy ν rate
local notation "G[" b "]" => cirSquareRootGammaFibre hν hr b
local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))

/-- The state-independent term of a price multiplier has compatible jets at
both physical weights, with precisely the cost of the square-root gamma vector. -/
theorem isCIRFibreJetPair_pureScalar :
    IsCIRFibreJetPair R (cirFixedFibreJet G[false] U) (cirFixedFibreJet G[true] U)
      s (‖G[false]‖ * N) (‖G[true]‖ * N) := by
  let _ : IsFiniteMeasure (γ[false]) := cirFactorEnergyMeasure_finite hν hr false
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  refine isCIRFibreJetPair_of_zero (isCIRFibreJet_fixedScalar hT s z G[false])
    ((isCIRFibreJet_fixedScalar hT s z G[true]).truncate (Nat.le_succ s)) ?_
  intro i
  filter_upwards [cirFixedFibreJet_ae G[false] U i 0,cirFixedFibreJet_ae G[true] U i 0] with t ht et
  filter_upwards [ht,et] with x hx ex
  exact (congrArg R ex).trans ((map_smul R _ _).trans
    ((congrArg (U i 0 t x • ·) (cirFactorFibreRestrictHeavy_squareRoot hν hr)).trans hx.symm))

end DufetelleMath.MathematicalFinance
