/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedState
import DufetelleMath.MathematicalFinance.CIRMarkedVarianceIntegrable
import DufetelleMath.MathematicalFinance.CIRPerturbedSignedWitnesses

/-! Projection of the physical variance used by the perturbed analytic state. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Law[" n "," p "," x "]" => cirPhysicalStateLaw hν hr hT n p x
local notation "Market[" n "," h "]" => @cirWeakMarketValue T (n+1) h

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Dir[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "Read[" n "," x "," j "," t "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.1 t
local notation "V[" e "]" => cirJointVarianceValue e

/-- All three fiber observations agree in the continuous scalar structures. -/
def IsCIRMarkedObservation (n : ℕ) (hs : 2 ≤ n+1) (h : Mark[n]) (e : Dir[n])
    (x : X[n]) (w y m k l : Z[n]) : Prop :=
    (∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x) ∧
    (∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x) ∧
    (∀ j t, ∀ᵐ z : ℝ ∂volume, cirScalarMomentRead hT n j t 0 l z =
      ∫ a, (rate*a/ν)*V[e] t (z,a)*(1 + Read[n,x,j,t] (z,a))
        ∂ProbabilityTheory.gammaMeasure ν rate) ∧
    IsCIRMarkedCalibration Market[n,h] Eval[hs,m] Eval[hs,k] Eval[hs,l] Eval[hs,w] Eval[hs,y]

/-- At every date, including zero, the full variance with the joint factor
perturbation projects to the prescribed target against the true price marginal. -/
def HasCIRMarkedProjection (n : ℕ) (hs : 2 ≤ n+1) (a : ℝ) (p : ℝ → ℝ → ℝ)
    (h : Mark[n]) (e : Dir[n]) (x : X[n]) (w y : Z[n]) : Prop :=
  HasCIRSpaceTimeLaw (Law[n,p,x]) ∧
  ∃ m k l : Z[n], IsCIRMarkedObservation hν hr hT n hs h e x w y m k l ∧
    ∀ t : Θ, Integrable (cirMarkedPriceVariance ν rate a Eval[hs,w] V[e] t) (Law[n,p,x] t) ∧
      IsCIRMarkedPhysicalSlice ν rate a (p t.val) Market[n,h] Eval[hs,m] Eval[hs,w] V[e]
        t (Law[n,p,x] t)

theorem IsCIRMarkedObservation.projection (n : ℕ) (hs : 2 ≤ n+1) (a : ℝ) (p : ℝ → ℝ → ℝ)
    (h : Mark[n]) (e : Dir[n]) (x : X[n]) (w y m k l : Z[n])
    (hp : IsCIRRegularReference ν rate T p)
    (hx : IsCIRNonnegativeState hν hr hT n x) (hρ : IsCIRProbabilityState hν hr hT n p x)
    (he : IsCIRMarkedObservation hν hr hT n hs h e x w y m k l) :
    HasCIRMarkedProjection hν hr hT n hs a p h e x w y := by
  have hw := IsCIRNonnegativeState.squareDensity hν hr hT n p hx hp
  have hl := hasCIRSpaceTimeLaw_of_squareDensity hν hr hw (fun t => (hρ.2 t).2.2)
  refine ⟨hl,m,k,l,he,?_⟩
  intro t
  have hm₀ := scalarPriceRepresentative_ae_of_cirPairedMomentTrace hν hr hT n hs
    m₀ m x t 0 (he.1 0 t 0)
  have hk₀ := scalarPriceRepresentative_ae_of_cirPairedMomentTrace hν hr hT n hs
    m₁ k x t 0 (he.2.1 0 t 0)
  have el : scalarPriceRepresentative hT.le hs l t =ᵐ[volume] cirScalarMomentRead hT n 0 t 0 l :=
    scalarPriceRepresentative_ae hT.le hs l 0 t
  have hl₀ := el.trans (he.2.2.1 0 t)
  let H := weakMarketRepresentative (n+1+1) 0 (h t)
  let W := scalarPriceRepresentative hT.le hs w t
  have hi := HasCIRSpaceTimeLaw.integrable_markedVariance ν rate a hl Eval[hs,w] e t
    W.continuous.measurable (C := ‖W‖) (fun z => W.norm_coe_le_norm z)
  let u := Read[n,x,0,t]
  exact ⟨hi,isCIRMarkedPhysicalSlice_of_moments hν hr ((0 : ℤ) : ℝ) a (p t.val) (hp.1 t) t
    Market[n,h] Eval[hs,m] Eval[hs,k] Eval[hs,l] Eval[hs,w] Eval[hs,y] he.2.2.2
    H.continuous.measurable (B := ‖H‖) (fun z => H.norm_coe_le_norm z)
    V[e] (cirJointVarianceValue_measurable e t) (C := ‖e‖) (cirJointVarianceValue_bound e t)
    u (hx t 0).1 (hρ.2 t).1 hm₀ hk₀ hl₀ (Law[n,p,x] t) rfl (hρ.2 t).2.2 hi⟩

end DufetelleMath.MathematicalFinance
