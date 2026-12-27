/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedJointVarianceDenominator
import DufetelleMath.MathematicalFinance.CIRMarkedMomentReconstruction
import DufetelleMath.MathematicalFinance.CIRJointVarianceDirections
import DufetelleMath.MathematicalFinance.CIRPairedObservationLinear

/-! Joint analytic dependence of the marked denominator on the two-weight state and variance. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section
variable {ν rate T : ℝ} {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "γ" => gammaMeasure ν rate
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "H[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false) : Type)
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

private theorem liftMarkedTraces (hν : 1 < ν) (hr : 0 < rate)
    (σ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (p : ∀ j : ℤ, Θ → Y → W[j])
    (hp : ∀ y z, (∀ j t, p j t y = p j t z) → y = z)
    (a : ∀ j : ℤ, Θ → Z → H[j])
    (e : X → Θ → State → ℝ) (hm : ∀ x t, Measurable (e x t))
    (hb : ∀ x t, ∃ C : ℝ, ∀ z, ‖e x t z‖ ≤ C)
    (he : ∀ t z, IsLinearMap ℝ (fun x => e x t z)) (s : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hl : ∀ j t, IsCIRLinearObservation δ (p j t))
    (ha : ∀ j t, IsCIRLinearObservation σ (a j t))
    (h : letI := σ.1; letI := δ.1; ∀ x u, ∃ U,
      ‖U‖ ≤ cirMarkedFactorJetBound ν s ‖x‖ (R+‖u‖) ∧
      ∀ j t, ∀ᵐ r : ℝ ∂volume, p j t U r =
        ∫ y, (rate*y/ν)*e x t (r,y)*(1 + a j t u (r,y)) ∂γ) :
    HasCIRMarkedMoment ν rate T σ δ p a e (cirMarkedMomentBudget ν s) R :=
  hasCIRMarkedMoment_of_traces hν hr σ δ p hl hp a ha e hm hb he s R hR h

end

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Dates" => Icc (0 : ℝ) T
local notation "V[" n "," j "," t "," k "," u "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) k j (u).val.1).val.1 t

local notation "D[" n "]" => cirJointVarianceDirections T (n+1)
local notation "R[" t "]" =>
  max 1 (Real.sqrt t)*Real.sqrt ((cirEnergyMeasure ν rate 0 false).real univ)

/-- Joint analyticity, operator bounds and all price-band integrals for the
physical perturbation π[m eᵥ (1+u)] on a common time horizon. -/
def HasCIRPairedMarkedMoment (n : ℕ) (T₀ : ℝ) : Prop :=
  HasCIRMarkedMoment (X := D[n]) (Z := X[n]) (Y := Y[n]) ν rate T N[n] (cirScalarMomentStructure hT n)
    (fun j t => cirScalarMomentRead hT n j t 0)
    (fun j t (u : X[n]) => V[n,j,t,0,u]) cirJointVarianceValue (cirMarkedMomentBudget ν (n+1)) R[T₀]

set_option linter.defProp false in
private noncomputable def liftMarkedMoment (n : ℕ) (T₀ : ℝ) :=
  liftMarkedTraces (X := D[n]) (Z := X[n]) (Y := Y[n]) hν hr N[n] (cirScalarMomentStructure hT n)
    (fun j t => cirScalarMomentRead hT n j t 0)
    (fun _ _ => cirUniformScalarPriceTimeSpace_ext hT.le (n+1))
    (fun j t (u : X[n]) => V[n,j,t,0,u])
    cirJointVarianceValue cirJointVarianceValue_measurable
    (fun x t => ⟨‖x‖,cirJointVarianceValue_bound x t⟩) cirJointVarianceValue_linear
    (n+1) R[T₀] (mul_nonneg (le_max_of_le_left zero_le_one) (Real.sqrt_nonneg _))

/-- Uniform in the length of the initial interval. The bound for the bilinear
operator is independent of its center, horizon and gamma rate. -/
theorem cirPairedEnergyJet_markedMoment (n : ℕ) {T₀ : ℝ} (hle : T ≤ T₀) :
    HasCIRPairedMarkedMoment hν hr hT n T₀ := by
  have lift := liftMarkedMoment hν hr hT n T₀
  have scalar := cirScalarMomentRead_isLinear hT n
  have physical := cirPairedLightPivot_isLinear hν hr hT n
  have realized (x : D[n]) := exists_cirPairedJointVarianceDenominator hν hr hT n hle
    (cirJointVarianceValue x) (cirJointVarianceValue_smooth x) (norm_nonneg x)
    (cirJointVarianceValue_price_bound x) (cirJointVarianceValue_price_continuous x)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp3 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `scalar)
      (← Lean.Meta.getFVarFromUserName `physical)
      (← Lean.Meta.getFVarFromUserName `realized)
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The conclusion does not have the requested type"
    return proof

end DufetelleMath.MathematicalFinance
