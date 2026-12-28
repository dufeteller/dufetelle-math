/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedPhysicalSlice
import DufetelleMath.MathematicalFinance.CIRSpaceTimeCoefficients
import DufetelleMath.MathematicalFinance.CIRScalarMomentFiber
import DufetelleMath.MathematicalFinance.CIRScalarJointContinuity

/-! Exact variance projection of the noncentered market solution at every date. -/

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
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Law[" n "," p "," x "]" => cirPhysicalStateLaw hν hr hT n p x
local notation "Market[" n "," h "]" => @cirWeakMarketValue T (n+1) h

/-- Calibration for specified profiles. Keeping the witnesses explicit
allows the weak equation and the projected variance to share a multiplier. -/
def IsCIRCalibratedProfile (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c : B) (p : ℝ → ℝ → ℝ) (h : Mark[n]) (x : X[n]) (m k w y : Z[n]) : Prop :=
    (∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x) ∧
    (∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x) ∧
    IsCIRRelativeCalibration Market[n,h] Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y] ∧
    HasCIRPhysicalCoefficients ν rate a ξ (c 0) Eval[hs,w] Eval[hs,y] (Law[n,p,x]) ∧
    ∀ t : Θ, IsCIRCalibratedPhysicalSlice ν rate a (p t.val) Market[n,h] Eval[hs,m] Eval[hs,w]
      t (Law[n,p,x] t)

/-- The same four physical profiles give the price marginal, the
projected variance, and all integrable entries of the frozen generator. -/
def HasCIRCalibratedState (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c : B) (p : ℝ → ℝ → ℝ) (h : Mark[n]) (x : X[n]) : Prop :=
  HasCIRSpaceTimeLaw (Law[n,p,x]) ∧
  ∃ m k w y : Z[n], IsCIRCalibratedProfile hν hr hT n hs a ξ c p h x m k w y

theorem isCIRCalibratedProfile_of_moments (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c : B) (p : ℝ → ℝ → ℝ) (h : Mark[n]) (x : X[n])
    (hp : IsCIRRegularReference ν rate T p)
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c 0 t x| ≤ C)
    (hx : IsCIRNonnegativeState hν hr hT n x) (hρ : IsCIRProbabilityState hν hr hT n p x)
    (m k w y : Z[n])
    (hm : ∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x)
    (hk : ∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x)
    (he : IsCIRRelativeCalibration Market[n,h] Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y]) :
    HasCIRSpaceTimeLaw (Law[n,p,x]) ∧ IsCIRCalibratedProfile hν hr hT n hs a ξ c p h x m k w y := by
  have hw := IsCIRNonnegativeState.squareDensity hν hr hT n p hx hp
  have hl := hasCIRSpaceTimeLaw_of_squareDensity hν hr hw (fun t => (hρ.2 t).2.2)
  have hi := HasCIRSpaceTimeLaw.coefficients ν rate a ξ (c 0) hl hc he
    (continuous_scalarPriceRepresentative hT.le hs w).measurable
    (continuous_scalarPriceRepresentative hT.le hs y).measurable
  refine ⟨hl,hm,hk,he,hi,?_⟩
  intro t
  have hm₀ := scalarPriceRepresentative_ae_of_cirPairedMomentTrace hν hr hT n hs
    m₀ m x t 0 (hm 0 t 0)
  have hk₀ := scalarPriceRepresentative_ae_of_cirPairedMomentTrace hν hr hT n hs
    m₁ k x t 0 (hk 0 t 0)
  have hh : Measurable (fun z => cirWeakMarketValue h (t,z)) :=
    (weakMarketRepresentative (n+1+1) 0 (h t)).continuous.measurable
  let u := (cirEnergyJetCoord hν hr hT.le false (n+1) 0 0 x.val.1).val.1 t
  exact isCIRCalibratedPhysicalSlice_of_moments hν hr ((0 : ℤ) : ℝ) a (p t.val) (hp.1 t) t
    Market[n,h] Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y] he hh u (hx t 0).1
    (hρ.2 t).1 hm₀ hk₀ (Law[n,p,x] t) rfl (hρ.2 t).2.2 (hi.1 t).2.2.1

theorem hasCIRCalibratedState_of_moments (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c : B) (p : ℝ → ℝ → ℝ) (h : Mark[n]) (x : X[n])
    (hp : IsCIRRegularReference ν rate T p)
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c 0 t x| ≤ C)
    (hx : IsCIRNonnegativeState hν hr hT n x) (hρ : IsCIRProbabilityState hν hr hT n p x)
    (m k w y : Z[n])
    (hm : ∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x)
    (hk : ∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x)
    (he : IsCIRRelativeCalibration Market[n,h] Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y]) :
    HasCIRCalibratedState hν hr hT n hs a ξ c p h x := by
  have h₀ := isCIRCalibratedProfile_of_moments hν hr hT n hs a ξ c p h x hp hc hx hρ m k w y hm hk he
  exact ⟨h₀.1,m,k,w,y,h₀.2⟩

end DufetelleMath.MathematicalFinance
