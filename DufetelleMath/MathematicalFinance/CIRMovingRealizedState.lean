/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketFlow
import DufetelleMath.MathematicalFinance.CIRMovingStateProjection
import DufetelleMath.MathematicalFinance.CIRMovingScalarField

/-! A calibrated continuous law and the scalar projection from the very same market witnesses. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : CIRMovingSurfaceAt a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "α" => cirMovingInitialTilt (T := T) hν hr a₀ a₁ r B ξ

variable (hT : 0 < T) (ht : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ} {b : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT.le (f)
local notation "hα" => cirMovingInitialTilt_upper hν hr s ht
local notation "hδ" => cirMovingInitialTilt_pos hν hr s
local notation "ha" => cirMovingInitialTilt_lower hν hr s ht

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) T)

local notation "B₀" => fun t x => a t x / 2 * Real.sqrt (rate / ν)
local notation "B₁" => fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate / ν)
local notation "C₀" => cirMovingMarketTransport a ρ ν rate ξ
local notation "C₁" => cirMovingMarketCovarianceValue ρ a b ν rate ξ

local notation "Z₀" => CIRWeakMarket T (n+1)
local notation "X" => cirPairedEnergyJet hν hr hT.le n
local notation "Rel[" v "]" => fun tx : Θ × ℝ => cirWeakMarketValue v tx / a tx.1 tx.2

variable (hs : 2 ≤ n+1) (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
local notation "Fw[" η "]" => (fun (v : Z₀) (x : X) =>
  IsCIRMovingCalibratedFlow hν hr hT n 0 h.surface (h.drifts hb 0) ht hs b hδ ha η Rel[v] x)
local notation "Prop₀[" P "," η "," v "," x "]" => IsCIRMovingAdditiveState
  hν hr hT α hα hδ ha n hs Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] P a (cirIncrementJetTolerance η) v x

local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Eval[" p "]" => fun tx : Θ × ℝ => scalarPriceRepresentative hT.le hs p tx.1 tx.2
local notation "D₀[" t "]" => cirPivotInverseTilt hν (rate:=rate) ((0:ℤ):ℝ) false
  (α t) ((hδ).le.trans (ha t))
local notation "U[" x "," t "]" => D₀[t]
  ((cirEnergyJetCoord hν hr hT.le false (n+1) 0 0 (x).val.1).val.1 t)
local notation "Law[" x "]" => (fun t : Θ =>
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (1 + U[x,t] z)))
local notation "A" => (fun tx : Θ × ℝ => a tx.1 tx.2)
local notation "C₀'" => (fun tx : Θ × ℝ => (h.drifts hb 0 tx.1).c tx.2)
local notation "Read[" ψ "]" => cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hδ ha ψ)
local notation "pm" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "pk" => (cirRelativeFactorScalarMomentProfiles hν hr).1

omit ι₀ ι₁ in
private theorem realized_market_bounds (η : ℝ) (w y : Z)
    (hi : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance η))
    (hp : ∀ t z, 0 < a t z) (t : Θ) (z : ℝ) :
    |a t z| ≤ a₁ ∧ |(h.drifts hb 0 t).c z| ≤ B ∧
    |scalarPriceRepresentative hT.le hs w t z| ≤ η ∧
    |scalarPriceRepresentative hT.le hs y t z| ≤ η := by
  have hu := scalarPriceRepresentative_pair_of_tolerance hT.le hs w y (ε:=η) hi t z
  exact ⟨(abs_of_pos (hp t z)).le.trans ((h.surface t).bounds z).2,
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((h.drifts hb 0 t).bound_c z),hu.1,hu.2.2.1⟩

local notation "cl" => clampTimeInterval hT.le
local notation "V[" w "]" => (fun z : ℝ × ℝ => rate/ν *
  (a (cl z.1) z.2 * (1+scalarPriceRepresentative hT.le hs w (cl z.1) z.2)))
local notation "Cor" => (fun z : ℝ × ℝ => ρ (cl z.1) z.2)
local notation "μe" => cirEnergyMeasure ν rate ((0:ℤ):ℝ) false
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Op" => (H →L[ℝ] H)

/-- All observed derivatives and the full physical calibration use the
same scalar fields as the two equations and arise from the given state. -/
def IsCIRMovingRealizedState (η : ℝ) (v : Z₀) (x : X) : Prop :=
  ∃ (m k w y : Z),
    (∀ i t j, cirScalarMomentRead hT n i t j m = Read[pm] i t j x) ∧
    (∀ i t j, cirScalarMomentRead hT n i t j k = Read[pk] i t j x) ∧
    ∃ hi : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance η),
    IsCIRRelativeCalibration Rel[v] Eval[m] Eval[k] Eval[w] Eval[y] ∧
    IsCIRMovingProjectedLaw hT ν rate ξ b A C₀' (cirWeakMarketValue v) Eval[m] Eval[w] Eval[y] Law[x] ∧
    ∃ F : ℝ → ℝ → Op, IsCIRMovingRealizedFlow (ξ:=ξ) hν hr 0 h.surface (h.drifts hb 0) hT
      (cirMovingIncrementAt hT.le hs w y (ε:=η) hi) b V[w] Cor Law[x] F

def HasCIRMovingStateRealization (η : ℝ) : Prop :=
  ∀ (v : Z₀) (x : X), IsCIRMovingPositiveTrace hν hr hT α n x → Fw[η] v x →
    IsCIRMovingRealizedState hν hr s hT ht hs h hb η v x

theorem cirMovingState_realization (hb' : 1 < b) (η : ℝ) :
    HasCIRMovingStateRealization hν hr s hT ht hs h hb η := by
  intro v x hpos hw
  -- Eliminate one witness at a time without generalizing the full graph.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let mut g := goal
    let mut wh ← Lean.Meta.getFVarFromUserName `hw
    for name in #[`m,`k,`w,`y] do
      let (next,h') ← g.withContext do
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType wh)
        let .app (.app (.const ``Exists [u]) dom) pred := ty
          | throwError "Missing moment or increment at {name}"
        let target ← g.getType
        let body := Lean.mkForall `he .default (pred.beta #[Lean.mkBVar 0]) target
        let step ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkForall name .default dom body)
        let proof := Lean.mkApp5 (Lean.mkConst ``Exists.elim [u]) dom pred target wh step
        g.assign proof
        let (_,g₁) ← step.mvarId!.intro1P
        let (f,g₂) ← g₁.intro1P
        return (g₂, Lean.mkFVar f)
      g := next
      wh := h'
    return some g
  have hf := he.2.2.2.2.1
  have hi := he.2.2.1
  have hp (t : Θ) (z : ℝ) : 0 < a t z :=
    (h.surface t).positive.trans_le ((h.surface t).bounds z).1
  have hbound := realized_market_bounds hT hs h hb η w y hi hp
  have hm₀ := fun t => he.1 0 t 0
  have hk₀ := fun t => he.2.1 0 t 0
  let alpha := α
  let delta := cirMovingPrincipalRadius hν hr a₀ a₁ r / 2
  have hd := hδ
  have hl := ha
  have hm₁ := pm
  have hk₁ := pk
  let one : ℝ → ℝ := fun _ => 1
  let factor : ℝ → ℝ := fun z => rate*z/ν
  let zero : ℤ := 0
  -- Apply the same checked fiber theorem to both observations. Explicit
  -- arguments avoid inferring the paired graph from a scalar projection.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let params ← #[`ν,`rate,`T,`hν,`hr,`hT,`ι₀,`ι₁,`alpha,`delta,`hd,`hl,`n,`hs].mapM
      (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let base := Lean.mkAppN (Lean.mkConst ``scalarPriceRepresentative_ae_of_cirMovingRead) params
    let j ← Lean.Meta.getFVarFromUserName `zero
    let mut g := goal
    for (name,data,obs) in #[(`hm,#[`one,`hm₁,`m,`x],`hm₀),(`hk,#[`factor,`hk₁,`k,`x],`hk₀)] do
      let extra ← data.mapM (fun fn => do return (← Lean.Meta.getFVarFromUserName fn))
      let read ← Lean.Meta.getFVarFromUserName obs
      let .forallE _ time _ _ ← Lean.Meta.whnf (← Lean.Meta.inferType read)
        | throwError "Expected the order-zero observation at all times"
      let t := Lean.mkBVar 0
      let prf := Lean.mkLambda `t .default time
        (Lean.mkApp3 (Lean.mkAppN base extra) t j (Lean.mkApp read t))
      let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
      let .ok ty := Lean.Kernel.check (← Lean.getEnv) ctx prf
        | throwError "Mismatched physical moment at {name}"
      let (_,g') ← (← g.assert name ty prf).intro1P
      g := g'
    return some g
  have hu := fun t => cirMovingUntilt_pivot_nonneg hν hr 0 h.surface ht t _ (hpos 0 t)
  have hfield := cirMovingScalar_frozenField (ξ:=ξ) hν hr hT h hs w y (η:=η) hi he.2.2.2.1
  have hre := he.2.2.2.2.2 hi V[w] Cor hfield
  refine ⟨m,k,w,y,he.1,he.2.1,hi,he.2.2.2.1,?_,hre⟩
  exact cirMovingProjectedLaw_of_moments hν hr hT hb'.le A C₀' (cirWeakMarketValue v)
    Eval[m] Eval[k] Eval[w] Eval[y] (fun t => U[x,t]) Law[x] hf.1 hf.2 (fun _ => rfl)
    hu hm hk he.2.2.2.1 (fun t => (h.varianceJets.smooth 0 t).continuous)
    (fun t => (h.drifts hb 0 t).smooth_c.continuous)
    (fun t => (weakMarketRepresentative (n+1+1) 0 (v t)).continuous)
    (continuous_scalarPriceRepresentative hT.le hs w)
    (continuous_scalarPriceRepresentative hT.le hs y) hp hbound

end DufetelleMath.MathematicalFinance
