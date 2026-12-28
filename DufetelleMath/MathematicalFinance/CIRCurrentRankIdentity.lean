/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankDataValues
import DufetelleMath.MathematicalFinance.CIRRankDivergenceValues
import DufetelleMath.MathematicalFinance.CIRCurrentObservation

/-! The projected moment term in the signed source agrees with the physical rank pair. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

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
local notation "N" => cirScalarMomentStructure hT n
local notation "R" => @cirRankData Z (N).1 (N).2

/-- The two projected scalar inputs of the pure source. -/
def IsCIRProjectedRankData (p k v w : Z) : Prop := (v,w) = R p k

/-- The order-zero value of the projected rank load at each center,
with the rank data obtained from the two scalar observations. -/
theorem cirRankSource_eq_pair_ae (x : X) (p k v w : Z) (f : J)
    (her : IsCIRProjectedRankData hT n p k v w)
    (hM : ∀ t : Θ, cirScalarMomentRead hT n j t 0 p = cirPairedMomentTrace hν hr hT n hp j t 0 x)
    (hK : ∀ t : Θ, cirScalarMomentRead hT n j t 0 k = cirPairedMomentTrace hν hr hT n hk j t 0 x)
    (hf : P v w (cirConstantCoefficientJet A) D c E f) :
    ∀ᵐ t ∂τ, ∀ b e l m : B,
      (∀ᵐ z ∂μ, b z = a ∧ e z = a/2*(1+q 0 t z.1) ∧ l z = c 0 t z.1 ∧ m z = (1/2 : ℝ)*E 0 t z.1) →
      F[f] t = cirLocalDivergencePair hν hr (j : ℝ) b e ((1/2 : ℝ) • l) m
        (cirProjectedRankProfile hν hr (j : ℝ) (G[x] t)) := by
  let PropR (s : Z × Z) : Prop := ∀ i, ∀ᵐ t ∂τ, ∀ᵐ y ∂volume,
    W[s.1,i,t] y = W[k,i,t] y - W[p,i,t] y ∧
    W[s.2,i,t] y = (1/2 : ℝ) * (W[k,i,t] y - W[p,i,t] y)
  have hR : PropR (v,w) := (congrArg PropR (show (v,w) = R p k from her)).mpr (cirRankData_ae hT n p k j)
  have h₀ := IsCIRPairedPureSource.current_ae hν hr hT.le n a q c v w f hf j
  have h₁ := cirPairedEnergyJet_projectedRankProfile_ae hν hr hT n j x p k hM hK
  filter_upwards [h₀,h₁,hR 0,hR 1]
    with t ht hu hv hw b e l m he
  refine IsCIRPureCurrent.eq_rankPair hν hr (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
    W[v,0,t] W[v,1,t] W[w,0,t] W[w,1,t]
    (fun y => W[k,0,t] y - W[p,0,t] y) (fun y => W[k,1,t] y - W[p,1,t] y)
    b e l m (cirProjectedRankProfile hν hr (j : ℝ) (G[x] t)) (F[f] t) ht he ?_ hu.1 hu.2.1
  filter_upwards [cirEnergyMeasure_ae_of_price ν rate (j : ℝ) false hv,
    cirEnergyMeasure_ae_of_price ν rate (j : ℝ) false hw] with z h₀ h₁
  exact ⟨h₀.1,h₁.1,h₀.2,h₁.2⟩

end DufetelleMath.MathematicalFinance
