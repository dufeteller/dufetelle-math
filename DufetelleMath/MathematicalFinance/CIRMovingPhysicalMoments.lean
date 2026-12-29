/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingObservationReconstruction
import DufetelleMath.MathematicalFinance.CIRMovingMomentBudget

/-! Linear marginal and normalized variance moments with exactly the stationary budgets in conjugated coordinates. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
variable (hT : 0 < T) (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < d) (ha : ∀ t, d ≤ α t)
local notation "pt" => clampTimeInterval hT.le
local notation "P[" h "," t "]" => cirMovingGammaClass h (hd.le.trans (ha t))
variable (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule
set_option backward.isDefEq.respectTransparency false
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Z[" n "," j "," k "," u "]" => cirEnergyJetCoord hν hr hT.le false (n+1) k j u
local notation "Pair[" j "]" => cirVariableGammaPivotPairing hν hr (j:ℝ) false
local notation "path[" h "]" => cirMovingGammaPath α hd ha h

theorem HasCIRMovingPairedObservation.mono {n : ℕ} {g : C(Θ,H)} {K L : ℝ}
    (h : HasCIRMovingPairedObservation hT hν hr n g K) (hle : K ≤ L) :
    HasCIRMovingPairedObservation hT hν hr n g L := by
  let read := cirMovingPairedRead hT hν hr n g
  have lift := @HasBoundedLinearMomentTraces.mono _ _ ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (cirScalarMomentRead hT n)
  -- Use the monotone bound with the same physical domain and scalar traces.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `read),
      (← Lean.Meta.getFVarFromUserName `K),
      (← Lean.Meta.getFVarFromUserName `L),
      (← Lean.Meta.getFVarFromUserName `h),
      (← Lean.Meta.getFVarFromUserName `hle)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) args
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.other msg) => throwError "{msg}"
      | .error _ => throwError "Kernel rejected the application"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The verified application has a different result type"
    return proof

theorem cirMovingObservation_of_test (n : ℕ)
    (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hs : ContDiff ℝ ∞ ψ) (hm : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) :
    HasCIRMovingPairedObservation hT hν hr n (path[hψ])
      (cirPairedMomentBudget (n+1) (Real.sqrt (∫ y, (ψ y)^2 ∂γ))
        (Real.sqrt (∫ y, (ψx y)^2 ∂γ))) := by
  obtain ⟨b,bx,hb,hx,he,hb',hm'⟩ := exists_cirMovingMatchedProfiles hT α hd ha hψ hψx hs hm
  have map := cirMovingObservation_of_profiles hT hν hr n (path[hψ]) b bx he hb' hm'
    (norm_nonneg (hψ.toLp ψ)) (norm_cirMovingGammaPath_le α hd ha hψ)
  rw [← cirMovingProfile_norm hψ,← cirMovingProfile_norm hψx]
  exact HasCIRMovingPairedObservation.mono hT hν hr map (cirMovingMomentBound_le (n+1) hb hx)

theorem cirMovingObservation_marginal (n : ℕ) :
    HasCIRMovingPairedObservation hT hν hr n
      (path[(cirRelativeMarginalScalarMomentProfiles hν hr).1])
      (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1)))) := by
  have h := cirRelativeMarginalScalarMomentProfiles hν hr
  have obs := cirMovingObservation_of_test hT α hd ha hν hr n h.1 h.2.1 contDiff_const h.2.2.1
  refine HasCIRMovingPairedObservation.mono hT hν hr obs ?_
  rw [h.2.2.2.1,h.2.2.2.2,Real.sqrt_one]

theorem cirMovingObservation_factor (n : ℕ) :
    HasCIRMovingPairedObservation hT hν hr n
      (path[(cirRelativeFactorScalarMomentProfiles hν hr).1])
      (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1) := by
  have h := cirRelativeFactorScalarMomentProfiles hν hr
  have obs := cirMovingObservation_of_test hT α hd ha hν hr n h.1 h.2.1 (by fun_prop) h.2.2.1
  refine HasCIRMovingPairedObservation.mono hT hν hr obs ?_
  rw [h.2.2.2.1,h.2.2.2.2,Real.sqrt_one]

end DufetelleMath.MathematicalFinance
