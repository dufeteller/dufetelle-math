/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCurrentRealization
import DufetelleMath.MathematicalFinance.CIRJointCurrentTrace
import DufetelleMath.MathematicalFinance.CIRFullScalarBounds
import DufetelleMath.MathematicalFinance.CIRJointReferenceBounds

/-! A small perturbation of either covariance profile on the total state. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n

local notation "A" => cirNormalizedPriceFactor ν rate a

local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

local notation "Dir" => (cirJointVarianceDirections T (n+1) : Type)
local notation "JAct" => @IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n A q c
local notation "Pair" => cirLocalDivergencePair hν hr (j : ℝ)
local notation "Full[" hs "," w "]" => cirFullScalarProfile hT n hs w

/-- A single field of bounded coefficients on each light band,
at almost every time and for each lift of the constant function. -/
def HasCIRJointActionField (ε : ℝ) (x : X) (f : J) : Prop :=
  ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 →
    ∃ b e k l : B, ‖b‖ ≤ ε ∧ ‖e‖ ≤ ε ∧ ‖k‖ ≤ ε ∧ ‖l‖ ≤ ε ∧
      F[f] t = Pair b e k l (U+G[x] t)

local notation "Θ" => Icc (0 : ℝ) T
local notation "Rep[" hs "," z "," t "]" => scalarPriceRepresentative hT.le hs z t

def IsCIRJointProfileBound (hs : 2 ≤ n+1) (w p : Z) : Prop :=
  ∀ (t : Θ) (x : ℝ), |Rep[hs,w,t] x| ≤ 2 ∧ |deriv (Rep[hs,w,t]) x| ≤ 2 ∧
    |Rep[hs,p,t] x| ≤ 2 ∧ |deriv (Rep[hs,p,t]) x| ≤ 2

theorem IsCIRJointCurrentTrace.bounded (hs : 2 ≤ n+1) {M δ : ℝ}
    (hM : 2 ≤ M) (ha : |a| ≤ M)
    (hdata : ∀ᵐ t ∂τ, Measurable (q 0 t) ∧ Measurable (c 0 t) ∧
      Measurable (cirCovarianceSourceValueJet c q 0 t) ∧
      ∀ x, |a/2*(1+q 0 t x)| ≤ M ∧ |c 0 t x| ≤ M ∧ |cirCovarianceSourceValueJet c q 0 t x| ≤ M)
    (m : Dir × Dir) (w p : Z) (x : X) (f : J)
    (hm : ‖m‖ ≤ δ) (hwp : IsCIRJointProfileBound hT n hs w p)
    (h₀ : @IsCIRJointCurrentTrace ν rate T hν hr hT ι₀ ι₁ n a q c j m w p x f) :
    HasCIRJointActionField hν hr hT n j (3*M^2*δ) x f := by
  have h₁ := scalarPriceRepresentative_bochner_ae hT.le hs w j
  have h₂ := scalarPriceRepresentative_bochner_ae hT.le hs p j
  refine (hdata.and (h₁.and (h₂.and h₀))).mono fun t ht U hU hX => ?_
  have hw := contDiff_scalarPriceRepresentative hT.le hs w (clampTimeInterval hT.le t)
  have hp := contDiff_scalarPriceRepresentative hT.le hs p (clampTimeInterval hT.le t)
  refine IsCIRJointCurrent.realize hT.le hν hr (j : ℝ) m t _ _ (ht.2.2.2 U hU hX)
    ht.2.1.1 ht.2.1.2 ht.2.2.1.1 ht.2.2.1.2 ht.1.1 ht.1.2.1 ht.1.2.2.1
    hw.continuous.measurable (hw.continuous_deriv le_rfl).measurable
    hp.continuous.measurable (hp.continuous_deriv le_rfl).measurable ha ?_ hm
  intro y
  have hb := hwp (clampTimeInterval hT.le t) y
  have hd := ht.1.2.2.2 y
  exact ⟨hd.1,hd.2.1,hd.2.2,hb.1.trans hM,hb.2.1.trans hM,
    hb.2.2.1.trans hM,hb.2.2.2.trans hM⟩

private theorem field_transfer {D Z₁ X₁ Y₁ : Type} [Norm D]
    (P : Z₁ → Z₁ → Prop) (R : D → Z₁ → Z₁ → X₁ → Y₁ → Prop)
    (Q : ℤ → D → Z₁ → Z₁ → X₁ → Y₁ → Prop)
    (F : ℤ → ℝ → X₁ → Y₁ → Prop)
    (δ K ε : ℝ) (hd : 0 < δ) (he : K = ε)
    (h : ∀ j m w p x f, R m w p x f → Q j m w p x f)
    (g : ∀ j m w p x f, ‖m‖ ≤ δ → P w p → Q j m w p x f → F j K x f) :
    ∃ r : ℝ, 0 < r ∧ ∀ m w p x f, ‖m‖ ≤ r → P w p → R m w p x f → ∀ i : ℤ, F i ε x f := by
  subst ε
  exact ⟨δ,hd,fun m w p x f hm hp hr i => g i m w p x f hm hp (h i m w p x f hr)⟩

/-- Uniformity in the state and the band. The two profiles
and their derivatives have a common bound. -/
def HasCIRBoundedJointAction (hs : 2 ≤ n+1) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (m : Dir × Dir) (w p : Z) (x : X) (f : J),
    ‖m‖ ≤ δ → IsCIRJointProfileBound hT n hs w p →
    JAct m w p x f → ∀ i : ℤ, HasCIRJointActionField hν hr hT n i ε x f

theorem cirJointSourceAction_bounded (hs : 2 ≤ n+1) {Q C ε : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hε : 0 < ε) : HasCIRBoundedJointAction hν hr hT n a q c hs ε := by
  obtain ⟨M,hM,ha,hdata⟩ := exists_cirJointReferenceBounds a hq hc
  have hpos : 0 < M := lt_of_lt_of_le zero_lt_two hM
  let δ := ε / (3*M^2)
  have he : 3*M^2*δ = ε := mul_div_cancel₀ _ (by positivity)
  have hd : 0 < δ := by unfold δ; positivity
  have read (j : ℤ) := @cirJointSourceAction_light ν rate T hν hr hT ι₀ ι₁ n a q c j Q C hq hc
  have step (j : ℤ) := @IsCIRJointCurrentTrace.bounded ν rate T hν hr hT ι₀ ι₁ n a q c j hs M δ hM ha hdata
  have lift := @field_transfer (Dir × Dir) Z X J _ (IsCIRJointProfileBound hT n hs) JAct
    (@IsCIRJointCurrentTrace ν rate T hν hr hT ι₀ ι₁ n a q c)
    (@HasCIRJointActionField ν rate T hν hr hT ι₀ ι₁ n) δ (3*M^2*δ) ε hd he
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`read,`step].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) vars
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
