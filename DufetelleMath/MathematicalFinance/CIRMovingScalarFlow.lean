/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingResolvedFlow
import DufetelleMath.MathematicalFinance.CIRMovingIncrementPath
import DufetelleMath.MathematicalFinance.CIRMovingScalarForward

/-! Joint forward and transition-law realization at the prescribed scalar increments. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (hT : 0 < T) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "A" => cirMovingLightDiagonal hν hr j s d hT'
local notation "D" => cirMovingFluxPath (a₀:=a₀) (a₁:=a₁) (r:=r) (ξ:=ξ) hν hr j false d
local notation "Dev" => cirMovingPhysicalDeviation hν hr j s hT'
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
local notation "Bal[" t "]" => IsCIRMovingRankBalance hν hr j (s t) ξ (d t) (t:ℝ) hb[t]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  {n : ℕ} (hs : 2 ≤ n+1)
local notation "Graph" => cirEnergyJetGraph (ν:=ν) (rate:=rate) hT.le false j
local notation "Tr" => cirJetTrace (ν:=ν) (rate:=rate) hT.le false j
local notation "Flux" => (Lp (H × H) 2 τ)
local notation "Eqn" => CIRPhysicalJetEquation ν rate (j:ℝ) T
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "π[" t "]" => clampTimeInterval hT.le t
local notation "Rep[" w "," t "]" => scalarPriceRepresentative hT.le hs w (π[t])
local notation "Pos" => IsCIRMovingGraphPositive (a₀:=a₀) (a₁:=a₁) (r:=r)
  (B:=B) (ξ:=ξ) hν hr j hT.le

local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "D₀[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false (R-L*(t:ℝ)) ha[t]
local notation "Law[" b "," u "]" => (fun t : Θ =>
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (1 + D₀[t] ((u).val.1 t) z)))
local notation "q[" b "]" => (fun x => b * cirPriceBandScore 0 x)

local notation "Op" => (H →L[ℝ] H)
local notation "At[" w "]" => (fun t x => (s (π[t])).a x * (1+Rep[w,t] x))
local notation "Ct[" y "]" => (fun t x => (d (π[t])).c x * (1+Rep[y,t] x))

/-- The probability forward equation and a realization for precisely
the same two scalar increments, whenever the physical field is specified. -/
def IsCIRMovingScalarFlow (b ε : ℝ) (w y : Z) (u : Graph) : Prop :=
  IsCIRMovingScalarForward hν hr j s d hT hT' hs b w y u ∧
  ∀ hi : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε),
    ∀ a ρ : ℝ × ℝ → ℝ, IsCIRFrozenField ν rate ξ At[w] Ct[y] a ρ →
      ∃ F : ℝ → ℝ → Op, IsCIRMovingRealizedFlow (ξ:=ξ) hν hr j s d hT
        (cirMovingIncrementAt hT.le hs w y (ε:=ε) hi) b a ρ Law[b,u] F

def HasCIRMovingScalarFlow (b ε : ℝ) (E : Eqn) : Prop :=
  ∀ (w y : Z) (u : Graph) (f : Flux), IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε) →
    (∃ g : G, u = Tr g ∧ E.light g = E.raw f) →
    IsCIRMovingResolvedInput hν hr j s d hT hT' hs q[b] w y u f →
    Pos u → IsCIRMovingScalarFlow hν hr j s d hT hT' hs b ε w y u

theorem cirMovingScalar_flow {b ε : ℝ} (hb : 1 < b) (hj : (j:ℝ) = 0)
    (ha : ∀ t, ContDiff ℝ 1 (s t).a)
    (hd : ∀ t x, (d t).D x = (deriv (s t).a x + (s t).a x * q[b] x + (s t).a x) / 2)
    (hl : ∀ t x, (d t).score x = cirMovingMarketScore b j x)
    (hc : HasCIRMovingCovariance s d ν rate ξ)
    (hξ : 0 < ξ) (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (hsd : HasCIRMovingPricePath s d)
    {E : Eqn} (h : IsCIRMovingJetEquation hν hr j s d hT.le hT' E) :
    HasCIRMovingScalarFlow hν hr j s d hT hT' hs b ε E := by
  intro w y u f hsmall hsol hf hn
  let m := cirMovingIncrementAt hT.le hs w y (ε:=ε) hsmall
  have hp (t : Θ) : ContDiff ℝ 1 (m t).p := contDiff_scalarPriceRepresentative hT.le hs w t
  have hq (t : Θ) : ContDiff ℝ 1 (m t).q := contDiff_scalarPriceRepresentative hT.le hs y t
  have hm (t : Θ) (x : ℝ) : |deriv (m t).q x| ≤ ε :=
    (scalarPriceRepresentative_pair_of_tolerance hT.le hs w y (ε:=ε) hsmall t x).2.2.2
  have hi := cirMovingScalar_incrementPath hT hs w y (ε:=ε) hsmall
  have hw := cirMovingScalar_forward (ε:=ε) hν hr j s d hT hT' hs hb hj ha hd hl hc h
  have fw := cirMovingResolved_flow hν hr j s d hT hT' m hb hj ha hd hl hc hp hq hm hξ ht hsd hi h
  constructor
  · exact hw w y u f hsmall hsol hf hn
  intro _
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `u),
      (← Lean.Meta.getFVarFromUserName `f),
      (← Lean.Meta.getFVarFromUserName `hsol),
      (← Lean.Meta.getFVarFromUserName `hf),
      (← Lean.Meta.getFVarFromUserName `hn)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `fw) args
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

end DufetelleMath.MathematicalFinance
