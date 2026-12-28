/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarketStatePositivity
import DufetelleMath.MathematicalFinance.CIRPerturbedStatePositivity
import DufetelleMath.MathematicalFinance.CIRPerturbedLightFluxDecomposition
import DufetelleMath.MathematicalFinance.CIRTotalActionField

/-! Positive densities from the signed observations of the analytic perturbed branch. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Rep[" hs "," z "," t "]" =>
  scalarPriceRepresentative hT.le hs z (clampTimeInterval hT.le t)

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "U" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "Mark" => CIRWeakMarket T (n+1)
local notation "Graph" => cirEnergyJetGraph (ν := ν) (rate := rate) hT.le false j
local notation "Zero" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) false j
local notation "Tr" => cirJetTrace (ν := ν) (rate := rate) hT.le false j

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Dir" => (cirJointVarianceDirections T (n+1) : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "Signed" => @IsCIRSignedPerturbedState ν rate T hν hr hT ι₀ ι₁ n
local notation "Small" => @HasCIRSmallTotalAction ν rate T hν hr hT ι₀ ι₁ n a q c

/-- Sufficient radius on both scalar increments, independent of the duration. -/
noncomputable def cirPerturbedSignRadius (ε : ℝ) :=
  min (cirIncrementJetTolerance ε) (cirIncrementJetTolerance 1)

theorem cirPerturbedSignRadius_pos {ε : ℝ} (he : 0 < ε) : 0 < cirPerturbedSignRadius ε :=
  lt_min (cirIncrementJetTolerance_pos he) (cirIncrementJetTolerance_pos zero_lt_one)

theorem IsCIRSignedPerturbedState.nonneg (hs : 2 ≤ n+1) (ξ : ℝ) {Q C κ β ε δ r : ℝ}
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : HasCIRLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c κ β stationary (R 0))
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C κ ε)
    (ht : IsCIRExtraTolerance ν rate (cirLightProfileBudget a Q C) κ δ)
    (hsize : r ≤ cirPerturbedSignRadius ε)
    (h : Mark) (u : Param) (x : X) (w y : Z)
    (hu : Small hs (ξ * Real.sqrt (a * rate / ν)) ξ δ u)
    (hw : Signed hs a ξ q c R stationary r h u x w y) :
    IsCIRNonnegativeState hν hr hT n x := by
  refine hw.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun l h₃ => h₃.elim fun v h₄ =>
    h₄.elim fun p h₅ => h₅.elim fun f h₆ => h₆.elim fun center h₇ => h₇.elim fun pure h₈ =>
    h₈.elim fun product h₉ => h₉.elim fun rank h₁₀ => h₁₀.elim fun extra ho => ?_
  have heq := ho.2.2.2
  have hi := heq.2
  have hf := hi.2.2
  have hdef := cirSignedMarketCenter_ae hν hr hT n a q c 0 hs ξ hq hc stationary center hf.1
  have hsrc := hf.2
  have hlast := hsrc.2.2.2
  have hpair := cirPerturbedLightFluxDecomposition_ae hν hr hT n a q c 0 hs hq hc x m k v p w y f
    center pure product rank extra heq.1 (fun t => ho.1 0 t 0) (fun t => ho.2.1 0 t 0)
    hlast.2.1 hsrc.1 hsrc.2.1 hsrc.2.2.1
  have hsmall : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε) :=
    le_trans hi.1 (le_trans hsize (min_le_left _ _))
  have hone : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance 1) :=
    le_trans hi.1 (le_trans hsize (min_le_right _ _))
  have hcorr := hlast.1
  let i₀ : ℤ := 0
  have hfield : HasCIRExtraField hν hr hT n 0 δ x extra := by
    -- Apply the proved implication to its witnesses. Kernel conversion checks
    -- the inherited normed structures without elaborator instance search.
    run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
      let vars ← #[`w,`y,`x,`extra,`hone,`hcorr,`i₀].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
      let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hu) vars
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
  have hpos := IsCIRPhysicalStateSolution.nonneg_of_perturbed hν hr hT n a q c 0 hs ξ
    stationary R hq hc hκ hβ hrf he htol ht x w y center f extra hlast.2.2 hsmall hdef hpair hfield
  exact fun t i => cirPairedEnergyJet_nonneg_one_add_pivot hν hr hT.le n x t (hpos t) i

end DufetelleMath.MathematicalFinance
