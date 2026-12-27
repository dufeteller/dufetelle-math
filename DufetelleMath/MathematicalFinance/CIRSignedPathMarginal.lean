/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStatePathMarginal
import DufetelleMath.MathematicalFinance.CIRCalibratedState

/-! Marginals determined by the two observed moments of the signed solution. -/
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

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "Mark" => CIRWeakMarket T (n+1)

local notation "I" => Icc (0 : ℝ) T₀
local notation "Traj" => ContinuousMap (↥Θ) (ℝ × ℝ)
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2

/-- Identify the marginals without making a second choice of the observed increments. -/
theorem HasCIRSignedWitnesses.pathMarginal (hs : 2 ≤ n+1) (ξ : ℝ) {Q C : ℝ} (p : ℝ → ℝ → ℝ)
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (R 0))
    (hp : IsCIRRegularReference ν rate T p)
    (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < p t z)
    (incl : Θ → I) (hι : ∀ t, (incl t).val = t.val) (r₀ : I → ℝ → ℝ)
    (href : HasCIRPricingReference ν rate p (fun t => q 0 t.val) (fun t => c 0 t.val) r₀ incl)
    (tol : ℝ) (h : Mark) (x : X) (hw : HasCIRSignedWitnesses hν hr hT n hs (cirConstantCoefficientJet A) D c E R stationary
      tol h x)
    (l : Z × Z)
    (hl : ∀ m k w y : Z,
      (∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x) →
      (∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x) →
      IsCIRRelativeCalibration (@cirWeakMarketValue T (n+1) h) Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y] →
      (w,y) = l)
    (P : Measure Traj)
    (hP : IsCIRRealizedPath hν hr hT.le ξ a p (fun t => q 0 t.val) (fun t => c 0 t.val) r₀ incl
      (fun t => scalarPriceRepresentative hT.le hs l.1 t)
      (fun t => scalarPriceRepresentative hT.le hs l.2 t) P) (t : Θ) :
    P.map (fun u => u t) = cirPhysicalStateLaw hν hr hT n p x t := by
  refine hw.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun v h₃ => h₃.elim fun r h₄ =>
    h₄.elim fun w h₅ => h₅.elim fun y h₆ => h₆.elim fun f h₇ => h₇.elim fun center h₈ =>
    h₈.elim fun pure h₉ => h₉.elim fun product h₁₀ => h₁₀.elim fun rank ho => ?_
  have heq := ho.2.2
  have hi := heq.2
  have hf := hi.2.2
  have hdef := cirSignedMarketCenter_ae hν hr hT n a q c 0 hs ξ hq hc stationary center hf.1
  have hsrc := hf.2
  have hpair := cirLightFluxDecomposition_ae hν hr hT n a q c 0 hs hq hc x m k v r w y f center
    pure product rank heq.1 (fun t => ho.1 0 t 0) (fun t => ho.2.1 0 t 0)
    hsrc.2.2.2.1 hsrc.1 hsrc.2.1 hsrc.2.2.1
  have he := hl m k w y ho.1 ho.2.1 hi.2.1
  let Law := fun z : Z × Z => IsCIRRealizedPath hν hr hT.le ξ a p
    (fun t => q 0 t.val) (fun t => c 0 t.val) r₀ incl
    (fun t => scalarPriceRepresentative hT.le hs z.1 t)
    (fun t => scalarPriceRepresentative hT.le hs z.2 t) P
  have hh : Law (w,y) := (congrArg Law he).mpr hP
  have hcl : ∀ t : Θ, clampTimeInterval hT.le t.val = t :=
    fun t => clampTimeInterval_apply_of_mem hT.le t.prop
  have hrep (z : Z) : (fun (t : Θ) (b : ℝ) => scalarPriceRepresentative hT.le hs z
      (clampTimeInterval hT.le t.val) b) = (fun (t : Θ) (b : ℝ) => scalarPriceRepresentative hT.le hs z t b) :=
    funext fun t => funext fun b => congrArg (fun u => scalarPriceRepresentative hT.le hs z u b) (hcl t)
  refine IsCIRPhysicalStateSolution.path_of_signed hν hr hT n a q c hs ξ p stationary R
    hq hc hrf hp hpos incl hι r₀ href x w y center f hsrc.2.2.2.2 hdef hpair ?_ t
  exact (congrArg₂ (fun W Y => IsCIRRealizedPath hν hr hT.le ξ a p
    (fun t => q 0 t.val) (fun t => c 0 t.val) r₀ incl W Y P) (hrep w) (hrep y)).mpr hh

end DufetelleMath.MathematicalFinance
