/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaFibrePath
import DufetelleMath.MathematicalFinance.CIRMovingFibreJetChain
import DufetelleMath.MathematicalFinance.CIRPureScalarFibre

/-! Paired pure jets for both currents after conjugation by the moving tilt. -/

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

variable (z : cirScalarBochnerJetDomain hT s)
local notation "N" => cirScalarTimeJetNorm (s := s) hT z
local notation "U" => cirScalarBochnerJet hT s z

def HasCIRMovingScalarFibre {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : C(Icc (0:ℝ) T,E)) : Prop :=
    IsCIRFibreJet (cirMovingFibreJet hT e U) (s+1) (‖e‖ * N)

/-- Multiplication by a continuous path of factor vectors preserves the entire price chain. -/
theorem isCIRFibreJet_movingScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : C(Icc (0:ℝ) T,E)) :
    HasCIRMovingScalarFibre hT s z e :=
  isCIRFibreJet_moving hT e (norm_cirScalarBochnerJet_le hT s z)
    (cirScalarBochnerJet_ae hT s z) (cirScalarBochnerJet_weakTest hT s z)

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)
local notation "R" => cirFactorFibreRestrictHeavy ν rate
local notation "G[" b "]" => cirMovingRootFibrePath hν hr α hα b
local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))

def HasCIRMovingScalarFibrePair : Prop :=
    IsCIRFibreJetPair R (cirMovingFibreJet hT G[false] U) (cirMovingFibreJet hT G[true] U)
      s (‖G[false]‖ * N) (‖G[true]‖ * N)

/-- The state-independent term of a price multiplier has compatible jets at
both physical weights, with precisely the cost of the square-root gamma vector. -/
theorem isCIRFibreJetPair_movingScalar :
    HasCIRMovingScalarFibrePair hT s z hν hr α hα := by
  let _ : IsFiniteMeasure (γ[false]) := cirFactorEnergyMeasure_finite hν hr false
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  refine isCIRFibreJetPair_of_zero (isCIRFibreJet_movingScalar hT s z G[false])
    (IsCIRFibreJet.truncate (isCIRFibreJet_movingScalar hT s z G[true]) (Nat.le_succ s)) ?_
  intro i
  filter_upwards [cirMovingFibreJet_ae hT G[false] U i 0,cirMovingFibreJet_ae hT G[true] U i 0] with t ht et
  filter_upwards [ht,et] with x hx ex
  exact (congrArg R ex).trans ((map_smul R _ _).trans
    ((congrArg (U i 0 t x • ·) (cirMovingRootFibre_restrict hν hr (hα (projIcc 0 T hT t)))).trans hx.symm))

end DufetelleMath.MathematicalFinance
