/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterFlux
import DufetelleMath.MathematicalFinance.CIRMovingRankFluxMatch
import DufetelleMath.MathematicalFinance.CIRMovingReadProjection
import DufetelleMath.MathematicalFinance.CIRMovingPairedObservation

/-! The projected moving rank flux on the true deviation, for the two observed moments. -/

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

def HasCIRMovingRankFlux : Prop :=
  ∀ (x : X) (p a v w : Z) (f : J), IsCIRProjectedRankData hT n p a v w →
    (∀ t : Θ, cirScalarMomentRead hT n j t 0 p = Read[hp] t 0 x) →
    (∀ t : Θ, cirScalarMomentRead hT n j t 0 a = Read[hk] t 0 x) →
    P v w b c k l f →
    ∀ᵐ t ∂τ, Rank[t] Dev[x,t] (F[f,t]).1 (F[f,t]).2

theorem cirMovingRankFlux_pair_ae (h : Path) :
    HasCIRMovingRankFlux hν hr hT n j α hα s d q b c k l hd ha := by
  intro x p a v w f herm hm hk' hf
  let R (y : Z × Z) : Prop := ∀ i, ∀ᵐ t ∂τ, ∀ᵐ z ∂volume,
    W[y.1,i,t] z = W[a,i,t] z - W[p,i,t] z ∧
    W[y.2,i,t] z = (1/2 : ℝ) * (W[a,i,t] z - W[p,i,t] z)
  unfold IsCIRProjectedRankData at herm
  have he : R (v,w) := (congrArg R herm).mpr (cirRankData_ae hT n p a j)
  have he' := hf.light_pointwise_ae h.price h.drift h.transport h.correction j
  have hm' := cirMovingRead_projected hν hr hT.le (n+1) j α hd ha (G[x]) p a hm hk'
  filter_upwards [he 0,he 1,he',hm'] with t h₀ h₁ ht hx
  rw [cirMovingProjIcc_eq_clamp] at ht
  exact cirMovingPureValues_rank hν hr j _ _ _ (h.coeff t)
    Dev[x,t] _ _ W[p,0,t] W[p,1,t] W[a,0,t] W[a,1,t] W[v,0,t] W[v,1,t] W[w,0,t] W[w,1,t]
    hx.1 hx.2 h₀ h₁ ht

end DufetelleMath.MathematicalFinance
