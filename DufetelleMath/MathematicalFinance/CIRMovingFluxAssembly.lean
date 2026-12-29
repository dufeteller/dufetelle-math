/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxDecomposition
import DufetelleMath.MathematicalFinance.CIRMovingIncrementFlux
import DufetelleMath.MathematicalFinance.CIRMovingRankSourceFlux

/-! From paired source identities to the signed decomposition at almost every time. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open BanachLSV
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
variable {ν rate T a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (j : ℤ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "π₀" => clampTimeInterval hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" z "," t "]" => cirFluxJetCoord hν hr false (n+1) (z).val.1 0 j t
local notation "G[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "U[" x "," t "]" => (G[x]).val.2 t
local notation "Rep[" hs "," z "," t "]" => scalarPriceRepresentative hT.le hs z (π₀ t)
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (q : ℝ → ℝ) (b c k l : ℕ → ℝ → ℝ → ℝ)
local notation "P" => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα
local notation "Price[" t "]" => IsCIRMovingPriceFlux hν hr j (s (π₀ t)) (d (π₀ t))
local notation "Mixed[" t "]" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j (d (π₀ t))
local notation "C[" t "]" => cirMovingReferenceGraph hν hr (j:ℝ) false (hα (π₀ t))
local notation "Path" => HasCIRMovingFluxPath hT.le ν rate s d q b c k l

variable {δ : ℝ} (hd : 0 < δ) (ha : ∀ t, δ ≤ α t)
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "Read[" h "]" => cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hd ha h) j
local notation "D[" t "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false (α (π₀ t))
  (hd.le.trans (ha (π₀ t)))
local notation "Q" => cirConstantMarginalProjection hν hr (j:ℝ) false
local notation "Dev[" x "," t "]" => (D[t] U[x,t] - (Q (D[t] U[x,t])).val)
local notation "Rank[" t "]" => IsCIRMovingRankValues hν hr j (s (π₀ t)) (d (π₀ t)) (α (π₀ t)) q

def HasCIRMovingFluxDecomposition (hs : 2 ≤ n+1) : Prop :=
  ∀ (x : X) (p a v w z b₀ b₁ : Z) (f center pure product rank : J),
    IsCIRScalarCenter hT.le (n+1) z → IsCIRProjectedRankData hT n p a v w →
    (∀ t : Θ, cirScalarMomentRead hT n j t 0 p = Read[hp] t 0 x) →
    (∀ t : Θ, cirScalarMomentRead hT n j t 0 a = Read[hk] t 0 x) →
    IsCIRSignedFluxSum hν hr n f center pure product rank →
    P z z b c k l center → P b₀ b₁ b c k l pure → ProdSrc b₀ b₁ x b c k l product →
    P v w b c k l rank →
    ∀ᵐ t ∂τ, IsCIRMovingFluxDecomposition hν hr j (s (π₀ t)) (d (π₀ t))
      (α (π₀ t)) (hα (π₀ t)) q Rep[hs,b₀,t] Rep[hs,b₁,t] U[x,t] Dev[x,t] F[f,t]

theorem cirMovingFluxDecomposition_ae (hs : 2 ≤ n+1) (h : Path) :
    HasCIRMovingFluxDecomposition hν hr hT n j α hα s d q b c k l hd ha hs := by
  intro x p a v w z b₀ b₁ f center pure product rank hz herm hm hk' hsum h₀ h₁ h₂ h₃
  have centerEq := cirMovingCenterFlux_ae hν hr hT n j α hα s d q b c k l h
  have incEq := cirMovingIncrementFlux_ae hν hr hT n j α hα s d q b c k l hs h
  have rankEq := cirMovingRankFlux_pair_ae hν hr hT n j α hα s d q b c k l hd ha h
  -- Apply the three typed implications without unfolding the norms on the paired jet spaces.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let mut g := goal
    for (name, fn, ns) in #[
        (`hc,`centerEq,#[`z,`center,`hz,`h₀]),
        (`hi,`incEq,#[`b₀,`b₁,`x,`pure,`product,`h₁,`h₂]),
        (`hrk,`rankEq,#[`x,`p,`a,`v,`w,`rank,`herm,`hm,`hk',`h₃])] do
      let f ← Lean.Meta.getFVarFromUserName fn
      let args ← ns.mapM Lean.Meta.getFVarFromUserName
      let proof := Lean.mkAppN f args
      let env ← Lean.getEnv
      let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
      let ty ← match Lean.Kernel.check env ctx proof with
        | .ok ty => pure ty
        | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input to {fn} at argument {app.getAppNumArgs}"
        | .error _ => throwError "Kernel rejected the application of {fn}"
      let (_,g') ← (← g.assert name ty proof).intro1P
      g := g'
    return some g
  have he := ((IsCIRSignedFluxSum.light_ae hν hr n hsum j).and hc).and (hi.and hrk)
  refine he.mono ?_
  intro t ht
  exact ⟨F[center,t],F[pure,t],F[product,t],F[rank,t],ht.1.1,ht.1.2.1,ht.1.2.2,
    ht.2.1.1,ht.2.1.2,ht.2.2⟩

end DufetelleMath.MathematicalFinance
