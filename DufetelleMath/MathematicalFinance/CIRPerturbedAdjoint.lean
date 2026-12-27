/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarJetAction
import DufetelleMath.MathematicalFinance.CIRFourTermAdjoint
import DufetelleMath.MathematicalFinance.CIRJointJetVariation

/-! Marked price adjoints for both covariance terms and the perturbed vertical current. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable (hT : 0 ≤ T) (hs : 2 ≤ s)
local notation "Space" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "Eval" => scalarPriceRepresentative hT hs

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "R" => (Θ → ℝ → ℝ)
local notation "Fix[" u "]" => (fun r : Ω => u r.1 r.2.1)
local notation "Val[" w "]" => (fun y t z => 1 + Eval (w y) t z)
local notation "Der[" w "]" => (fun y t => deriv (Eval (w y) t))
local notation "Jet[" w "]" => (fun y => V (w y))
local notation "Dx[" w "]" =>
  (fun y t (z : Z) => deriv (fun x => V (w y) t (x,z.2)) z.1)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "Graph" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (Graph →L[ℝ] Graph →L[ℝ] ℝ)
local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "P" => IsCIRScalarJetForm hT hs hν hr ξ j
local notation "J" => IsCIRJointJetForm hT hs hν hr j
local notation "F" => IsCIRVerticalTimeForm hν hr ξ j
local notation "Coef[" c "," q "]" =>
  (fun t z => deriv (c t) z + c t z * q t z)
local notation "OneForm" => IsCIRSingleTimeForm (ν := ν) (rate := rate) j
local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) j
local notation "Four" => IsCIRFourTermForm (ν := ν) (rate := rate) j

/-- The extra mixed coefficient has a relative part against the original
covariance and a part against the unit-correlation covariance. This
decomposition needs no lower bound on the absolute correlation. -/
def IsCIRPerturbedTimeForm (a b : ℝ) (q c r : R) (w p : D → Space)
    (u v : D → Pair) (g : D →L[ℝ] Factor) (y : D) (i : Θ) (A : Y) : Prop :=
  Four (P a q c r w p) (J a q c Coef[c,q] w p u)
    (J a q (fun _ _ => b) (fun t z => b * q t z) w p v) (fun x => F (g x)) y i A

local notation "Joint" => IsCIRPerturbedTimeForm hT hs hν hr ξ j

/-- The admissible neighborhood of markets is fixed before the choice
of dates, marks and terminal functional. -/
def HasCIRPerturbedAdjoint : Prop :=
  ∀ {T₀ a Q C N κ β ε : ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ}, 0 < κ → 0 ≤ β →
    HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β →
    IsCIRLightTolerance hν hr ξ j a Q C κ ε →
    ∀ {ι : Θ → Icc (0 : ℝ) T₀}, Measurable ι →
    IsCIRBoundedMultiplier Fix[q ∘ ι] → IsCIRBoundedMultiplier Fix[c ∘ ι] →
    IsCIRBoundedMultiplier (fun z : Ω => deriv (c (ι z.1)) z.2.1) →
    ∀ (b : ℝ) (w p : D → Space) (u v : D → Pair) (g : D →L[ℝ] Factor),
    (∀ᶠ y in 𝓝 0, IsCIRScalarPricingInput hT w p y ε) →
    AnalyticAt ℝ u 0 → AnalyticAt ℝ v 0 → u 0 = 0 → v 0 = 0 →
    ∀ᶠ y in 𝓝 0, Uni (Joint a b (q ∘ ι) (c ∘ ι) (r ∘ ι) w p u v g) y

include T D iG iS s hT hs ν rate hν hr ξ j iF in
theorem cirPerturbedAdjoint :
    HasCIRPerturbedAdjoint (D := D) hT hs hν hr ξ j := by
  intro T₀ a Q C N κ β ε q c r hκ hβ hb ht ι hι hq hc hd b w p u v g hs₀ hu hv hu₀ hv₀
  have K₀ := cirLightProfileBudget_nonneg a Q C
  have hl := HasCIRFrozenBand.score hν hr ξ j hb hι
  have hS := @cirScalarJetAction T D iG iS s hT hs ν rate hν hr ξ j iF
  have ha := @hS T₀ a Q C N κ β ε q c r hb ht ι hι w p
  have hr₀ : ∀ᶠ y in 𝓝 0, HasCIRBandAction (ν := ν) (rate := rate) j
      (P a (q ∘ ι) (c ∘ ι) (r ∘ ι) w p) y (κ/2) (2*β) :=
    hs₀.mono fun y hy => @ha y hy
  have h₀ := hs₀.self_of_nhds
  have hJ := @cirJointJetVariation T D iG iS s hT hs ν rate hν hr j iF
  have h₁ := @hJ a (q ∘ ι) (c ∘ ι) Coef[c ∘ ι,q ∘ ι] 0 _ K₀ hl hq hc (hd.add (hc.mul hq)) w p u h₀.1 h₀.2.1 hu hu₀
  have hm := IsCIRBoundedMultiplier.const («Ω» := Ω) b
  have h₂ := @hJ a (q ∘ ι) (fun _ _ => b) (fun t z => b * q (ι t) z) 0 _ K₀ hl hq hm (hm.mul hq) w p v h₀.1 h₀.2.1 hv hv₀
  have h₃ := hasCIRSmallBandCorrection_vertical hν hr ξ j g
  have hu₁ := @cirScalarJetFormUniqueness T D s hT hs ν rate hν hr ξ j iF
  have hu₂ := @cirJointJetFormUniqueness T D s hT hs ν rate hν hr j iF
  have hA := @eventually_cirFourTermAdjoint ν rate hν hr j iF D Θ iG iS _
    (P a (q ∘ ι) (c ∘ ι) (r ∘ ι) w p)
    (J a (q ∘ ι) (c ∘ ι) Coef[c ∘ ι,q ∘ ι] w p u)
    (J a (q ∘ ι) (fun _ _ => b) (fun t z => b * q (ι t) z) w p v)
    (fun y => F (g y)) 0 (κ/2) (2*β) (half_pos hκ) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ)
    hr₀ h₁ h₂ h₃
  have hr₁ := fun (y : D) (i : Θ) (A B₀ : Y) =>
    @hu₁ a (q ∘ ι) (c ∘ ι) (r ∘ ι) w p y i A B₀
  have hr₂ := fun (y : D) (i : Θ) (A B₀ : Y) =>
    @hu₂ a (q ∘ ι) (c ∘ ι) Coef[c ∘ ι,q ∘ ι] w p u y i A B₀
  have hr₃ := fun (y : D) (i : Θ) (A B₀ : Y) =>
    @hu₂ a (q ∘ ι) (fun _ _ => b) (fun t z => b * q (ι t) z) w p v y i A B₀
  have hr₄ := fun (y : D) (i : Θ) (A B₀ : Y) =>
    @IsCIRVerticalTimeForm.unique ν rate T hν hr ξ j iF (g y) i A B₀
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`hr₁,`hr₂,`hr₃,`hr₄].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hA) vars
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
