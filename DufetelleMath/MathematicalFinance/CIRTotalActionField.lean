/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallJointAction
import DufetelleMath.MathematicalFinance.CIRExtraField
import DufetelleMath.MathematicalFinance.CIRVerticalField
import DufetelleMath.MathematicalFinance.CIRCorrectionProfileSmall

/-! All joint and vertical perturbations act on the same full light trace. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem field_join {E D Z X Y W : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Norm W]
    (σ : Σ M : NormedAddCommGroup Y, @NormedSpace ℝ Y _ M.toSeminormedAddCommGroup)
    (R Q : W → Z → Z → X → Y → Prop) (H : E → W → W → Prop)
    (V : D → X → Y → Prop) (φ : E →L[ℝ] D)
    (P : Z → Z → Prop) (L : Z → Z)
    (A B C : ℤ → X → Y → Prop) (δ η : ℝ)
    (h₀ : ∀ m w p x f, ‖m‖ ≤ δ → P w p → R m (L w) (L p) x f → ∀ i, A i x f)
    (h₁ : ∀ m w p x f, ‖m‖ ≤ η → P w p → Q m (L w) (L p) x f → ∀ i, A i x f)
    (hp : ∀ᶠ u in 𝓝 (0 : E), ∀ m l, H u m l → ‖m‖ < min δ η ∧ ‖l‖ < min δ η)
    (hv : ∀ᶠ d in 𝓝 (0 : D), ∀ {x f}, V d x f → ∀ i, B i x f)
    (hs : letI := σ.1
          ∀ i x f g v, A i x f → A i x g → B i x v → C i x (f + g + v)) :
    ∀ᶠ u in 𝓝 (0 : E), ∀ w p x f, P w p →
      IsCombinedSourceCorrection σ (IsSourceCorrectionSum σ R Q H) V φ u (L w) (L p) x f →
      ∀ i, C i x f := by
  let _ := σ.1
  have ht : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [map_zero] using φ.continuous.tendsto 0
  filter_upwards [hp,ht.eventually hv] with u hu hu' w p x f hwp h i
  obtain ⟨y,v,hy,hv,rfl⟩ := h
  obtain ⟨m,l,r,s,hm,hr,hs',rfl⟩ := hy
  have hsize := hu m l hm
  exact hs i x r s v (h₀ m w p x r (hsize.1.le.trans (min_le_left _ _)) hwp hr i)
    (h₁ l w p x s (hsize.2.le.trans (min_le_right _ _)) hwp hs' i) (hu' hv i)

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
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "Total" => @IsCIRTotalSourceCorrection ν rate T hν hr hT ι₀ ι₁ n A q c
local notation "Full[" hs "," w "]" => cirFullScalarProfile hT n hs w
local notation "Vert" => @IsCIRBoundedVerticalSource ν rate T hν hr hT.le ι₀ ι₁ n

/-- Spatial realization of the total additional flux at almost every date. -/
def HasCIRExtraField (ε : ℝ) (x : X) (f : J) : Prop :=
  ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 → S[2] U = 0 →
    HasCIRExtraFieldAt hν hr (j : ℝ) ε (U+G[x] t) (F[f] t)

def HasCIRVerticalField (ε : ℝ) (x : X) (v : J) : Prop :=
  ∀ᵐ t ∂τ, ∃ z : B × B × B, ‖z‖ ≤ ε ∧
      ∀ W : V, (∀ᵐ y ∂μ, S[0] W y = 1) → S[2] W = 0 → ∀ L : B,
      cirPhysicalFluxPairSource hν hr (j : ℝ) false L 0 (F[v] t) =
        cirPerturbedVerticalEnergyForm hν hr (j : ℝ) false z 0 (W + G[x] t)

private theorem field_of_sum {ε : ℝ} (x : X) (f g v : J)
    (hf : HasCIRJointActionField hν hr hT n j ε x f)
    (hg : HasCIRJointActionField hν hr hT n j ε x g)
    (hv : HasCIRVerticalField hν hr hT n j ε x v) :
    HasCIRExtraField hν hr hT n j ε x (cirSumInputs hν hr n (cirSumInputs hν hr n f g) v) := by
  have h₀ := cirSumInputs_light_ae hν hr n f g j
  have h₁ := cirSumInputs_light_ae hν hr n (cirSumInputs hν hr n f g) v j
  refine (h₁.and (h₀.and (hv.and (hf.and hg)))).mono fun t ht U hU hX hY => ?_
  refine hasCIRExtraFieldAt_of_sum hν hr (j : ℝ) (U+G[x] t) _ (F[f] t) (F[g] t) (F[v] t)
    (ht.1.trans (congrArg (· + F[v] t) ht.2.1))
    (ht.2.2.2.1 U hU hX) (ht.2.2.2.2 U hU hX) ?_
  exact ht.2.2.1.elim fun z hz => ⟨z,hz.1,hz.2 U hU hY⟩

/-- Smallness of all three components is tested on one parameter neighbourhood. -/
def HasCIRSmallTotalAction (hs : 2 ≤ n+1) (b ξ ε : ℝ) (u : Param) : Prop :=
  ∀ (w p : Z) (x : X) (f : J),
    IsCIRIncrementBound hT n w p (cirIncrementJetTolerance 1) →
    Total b ξ u Full[hs,w] Full[hs,p] x f →
    ∀ i : ℤ, HasCIRExtraField hν hr hT n i ε x f

theorem eventually_cirTotalSourceCorrection_small (hs : 2 ≤ n+1) (b ξ : ℝ) {Q C ε : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : Param), HasCIRSmallTotalAction hν hr hT n a q c hs b ξ ε u := by
  obtain ⟨δ,hδ,ref⟩ := cirJointSourceAction_small hν hr hT n a q c hs hq hc hε
  obtain ⟨η,hη,unit⟩ := cirJointSourceAction_small hν hr hT n a q (cirConstantCoefficientJet b)
    hs hq (isCIRBoundedPriceJet_const τ (n+2) b) hε
  have hp := cirJointCorrectionProfile_small T (n+1) (lt_min hδ hη)
  have hv : ∀ᶠ d in 𝓝 (0 : cirFactorDirections T), ∀ {x : X} {v : J}, Vert ξ d x v →
      ∀ i : ℤ, HasCIRVerticalField hν hr hT n i ε x v :=
    (eventually_cirVerticalField hν hr hT.le ξ hε).mono fun d hd => @hd n
  have add (i : ℤ) := field_of_sum hν hr hT n i (ε := ε)
  have lift := @field_join Param (cirFactorDirections T) Z X J (Dir × Dir) _ _ _ _ _
    (@cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n)
    (@IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n A q c)
    (@IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n A q (cirConstantCoefficientJet b))
    (@IsCIRJointCorrectionProfile T (n+1)) (Vert ξ)
    (ContinuousLinearMap.fst ℝ (cirFactorDirections T) (Dir × Dir))
    (fun w p => IsCIRIncrementBound hT n w p (cirIncrementJetTolerance 1))
    (cirFullScalarProfile hT n hs)
    (fun i => HasCIRJointActionField hν hr hT n i ε)
    (fun i => HasCIRVerticalField hν hr hT n i ε)
    (fun i => HasCIRExtraField hν hr hT n i ε) δ η
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`ref,`unit,`hp,`hv,`add].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
