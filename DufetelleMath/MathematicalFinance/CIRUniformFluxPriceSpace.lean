/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxDataFamily
import Foundations.Analysis.WeakFiniteJetPackage
import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative

/-! Weak price derivatives of uniformly local normalized CIR flux data. -/

open InnerProductSpace MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ" => fun j : ℤ => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => fun j : ℤ => (Lp ℝ 2 (μ j) : Type)
local notation "K" => cirUniformFluxDataFamily (T := T) hν hr heavy
local notation "X" => (K : Type)
local notation "P" => ℤ × Bool × cirInteriorTests

private noncomputable def fluxComponent (j : ℤ) (vertical : Bool) : (H j × H j) →L[ℝ] H j :=
  if vertical then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _

/-- Test the physical value of one normalized flux component. -/
noncomputable def cirUniformFluxValueTest (p : P) : X →L[ℝ] Lp ℝ 2 τ :=
  let ⟨j,vert,v⟩ := p
  let f := (memLp_cirInteriorTest_div_density hν hr (j : ℝ) heavy v).toLp
    (fun z => v.val z/cirEnergyDensity ν rate (j : ℝ) heavy z)
  (((innerSL ℝ f).comp (fluxComponent (ν := ν) (rate := rate) heavy j vert)).compLpL 2 τ).comp
    (cirUniformFluxDataFamily_eval hν hr heavy j)

/-- Test one component against the negative price derivative of the same
interior profile, in physical distributional coordinates. -/
noncomputable def cirUniformFluxWeakDerivativeTest (p : P) : X →L[ℝ] Lp ℝ 2 τ :=
  let ⟨j,vert,v⟩ := p
  let f := (memLp_cirInteriorTest_neg_priceDerivative_div_density hν hr (j : ℝ) heavy v).toLp
    (fun z => (-fderiv ℝ v.val z (1,0))/cirEnergyDensity ν rate (j : ℝ) heavy z)
  (((innerSL ℝ f).comp (fluxComponent (ν := ν) (rate := rate) heavy j vert)).compLpL 2 τ).comp
    (cirUniformFluxDataFamily_eval hν hr heavy j)

private noncomputable def cirUniformFluxPricePackage (n : ℕ) :=
  @weakFiniteJetPackage P X (Lp ℝ 2 τ) (K).normedAddCommGroup (K).normedSpace _ _
    (completeSpace_cirUniformFluxDataFamily (T := T) hν hr heavy) n
    (cirUniformFluxValueTest hν hr heavy) (cirUniformFluxWeakDerivativeTest hν hr heavy)

/-- A uniformly bounded finite weak price jet of the two physical flux components. -/
noncomputable def cirUniformFluxPriceSpace (n : ℕ) :=
  (cirUniformFluxPricePackage (T := T) hν hr heavy n).carrier

set_option linter.defProp false in
/-- Weak price compatibility is closed at every flux derivative order. -/
@[instance_reducible]
noncomputable def completeSpace_cirUniformFluxPriceSpace (n : ℕ) :=
  (cirUniformFluxPricePackage (T := T) hν hr heavy n).complete

/-- Evaluate a fixed-order normalized flux pair at one localization center. -/
noncomputable def cirUniformFluxPriceCoordinate (n : ℕ) (k : Fin (n+1)) (j : ℤ) :=
  (cirUniformFluxDataFamily_eval (T := T) hν hr heavy j).comp
    ((cirUniformFluxPricePackage (T := T) hν hr heavy n).evalCLM k)

end DufetelleMath.MathematicalFinance
