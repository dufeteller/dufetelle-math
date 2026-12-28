/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentRankIdentity
import DufetelleMath.MathematicalFinance.CIRCurrentIncrementIdentity
import DufetelleMath.MathematicalFinance.CIRCurrentRepresentatives
import DufetelleMath.MathematicalFinance.CIRSignedFluxCoordinates
import DufetelleMath.MathematicalFinance.CIRScalarSlice

/-! Identification of the signed divergence pair of a recalibration perturbation. -/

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

section Spatial

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirLocalDivergencePair hν hr j

/-- An equality of light pivot pairs on the total state and the projected
rank profile. It holds for every realization of the indicated classes. -/
def IsCIRLightFluxDecomposition (a : ℝ) (q c d w p : ℝ → ℝ)
    (u : V) (center f : H × H) : Prop :=
  ∀ (U : V), (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 →
    ∀ b e k l b' e' k' l' : B,
      (∀ᵐ z ∂μ, b z = a ∧ e z = a/2*(1+q z.1) ∧ k z = c z.1 ∧ l z = (1/2 : ℝ)*d z.1) →
      IsCIRCurrentIncrement (ν := ν) (rate := rate) j a q c d w (deriv w) p (deriv p) b' e' k' l' →
      f = -(center + J b' e' k' l' (U+u) + J b e ((1/2 : ℝ) • k) l (cirProjectedRankProfile hν hr j u))

end Spatial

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

/-- Every signed load of the fixed point has the required decomposition
at almost every date, in every light band. -/
theorem cirLightFluxDecomposition_ae (hs : 2 ≤ n+1) {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (x : X) (p k v r w y : Z) (f center pure product rank : J)
    (her : IsCIRProjectedRankData hT n p k v r)
    (hM : ∀ t : Θ, cirScalarMomentRead hT n j t 0 p = cirPairedMomentTrace hν hr hT n hp j t 0 x)
    (hK : ∀ t : Θ, cirScalarMomentRead hT n j t 0 k = cirPairedMomentTrace hν hr hT n hk j t 0 x)
    (hsum : IsCIRSignedFluxSum hν hr n f center pure product rank)
    (hpure : P w y (cirConstantCoefficientJet A) D c E pure)
    (hproduct : ProdSrc w y x (cirConstantCoefficientJet A) D c E product)
    (hrank : P v r (cirConstantCoefficientJet A) D c E rank) :
    ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      Rep[hs,w,t] Rep[hs,y,t] (G[x] t) (F[center] t) (F[f] t) := by
  have h₀ := IsCIRSignedFluxSum.light_ae hν hr n hsum j
  have h₁ := cirIncrementSources_eq_pair_ae hν hr hT n a q c j hq hc w y x pure product hpure hproduct
  have h₂ := cirRankSource_eq_pair_ae hν hr hT n a q c j x p k v r rank her hM hK hrank
  have hw := scalarPriceRepresentative_bochner_ae hT.le hs w j
  have hy := scalarPriceRepresentative_bochner_ae hT.le hs y j
  filter_upwards [h₀,h₁,h₂,hw,hy] with t ht hu hv ht₁ ht₂
  intro U hU hX b e l m b' e' l' m' hb hi
  have hi' := IsCIRCurrentIncrement.of_representatives (j : ℝ) hi ht₁.1 ht₁.2 ht₂.1 ht₂.2
  have eu := hu U hU hX b' e' l' m' hi'
  have ev := hv b e l m hb
  exact ht.trans (congrArg₂ (fun d k => -(F[center] t + d + k)) eu ev)

end DufetelleMath.MathematicalFinance
