/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightMarginal
import DufetelleMath.MathematicalFinance.CIRPhysicalProbability

/-! The total density of the physical solution as a path marginal. -/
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
local notation "μ" => cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "E" => cirCovarianceSourceValueJet c q
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 (0 : ℤ)
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 (0 : ℤ) (x).val.1).val.2
local notation "Rep[" hs "," z "," t "]" =>
  scalarPriceRepresentative hT.le hs z (clampTimeInterval hT.le t)

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "U" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 (0 : ℤ) (x).val.1
local notation "Graph" => cirEnergyJetGraph (ν := ν) (rate := rate) hT.le false (0 : ℤ)
local notation "Zero" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) false (0 : ℤ)
local notation "Tr" => cirJetTrace (ν := ν) (rate := rate) hT.le false (0 : ℤ)

local notation "I" => Icc (0 : ℝ) T₀
local notation "Traj" => ContinuousMap (↥Θ) (ℝ × ℝ)

theorem IsCIRPhysicalStateSolution.path_of_signed (hs : 2 ≤ n+1) (ξ : ℝ) {Q C : ℝ} (p : ℝ → ℝ → ℝ)
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (R (0 : ℤ)))
    (hp : IsCIRRegularReference ν rate T p)
    (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < p t z)
    (incl : Θ → I) (hi : ∀ t, (incl t).val = t.val) (r : I → ℝ → ℝ)
    (href : HasCIRPricingReference ν rate p (fun t => q 0 t.val) (fun t => c 0 t.val) r incl)
    (x : X) (w y : Z) (center f : J) (hsol : U R f x)
    (hdef : ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ ((0 : ℤ) : ℝ) a (q 0 t) (c 0 t) stationary (F[center] t))
    (hpair : ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr ((0 : ℤ) : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      Rep[hs,w,t] Rep[hs,y,t] (G[x] t) (F[center] t) (F[f] t))
    {P : Measure Traj}
    (hP : IsCIRRealizedPath hν hr hT.le ξ a p (fun t => q 0 t.val) (fun t => c 0 t.val)
      r incl (fun t => Rep[hs,w,t.val]) (fun t => Rep[hs,y,t.val]) P) (t : Θ) :
    P.map (fun u => u t) = cirPhysicalStateLaw hν hr hT n p x t := by
  have h₀ := IsCIRPhysicalStateSolution.light hν hr hT.le n R hsol (0 : ℤ)
  let g : Zero := h₀.choose
  have hx : L[x] = Tr g := h₀.choose_spec.1
  have h₁ := (congrArg (fun u : Graph => ∀ᵐ t ∂τ,
    IsCIRLightFluxDecomposition hν hr ((0 : ℤ) : ℝ) a (q 0 t) (c 0 t) (E 0 t) Rep[hs,w,t] Rep[hs,y,t]
      (u.val.2 t) (F[center] t) (F[f] t)) hx).mp hpair
  let K := 2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹
  let b := fun z : Z => K * cirScalarTimeJetNorm (s := n+1) hT.le z
  have het : cirPhysicalStateLaw hν hr hT n p x t =
      (cirPriceGammaLaw ν rate (p t.val)).withDensity
        (fun z => ENNReal.ofReal (1 + (Tr g).val.1 t z)) :=
    congrArg (fun u : Graph => (cirPriceGammaLaw ν rate (p t.val)).withDensity
      (fun z => ENNReal.ofReal (1 + u.val.1 t z))) hx
  refine Eq.trans ?_ het.symm
  refine HasCIRMovingLightReference.totalLaw hν hr ξ ((0 : ℤ) : ℝ) hT n a q c
    (ε := max (b w) (b y)) p stationary (R 0) hq hc hrf
    (fun t => Rep[hs,w,t]) (fun t => Rep[hs,y,t]) g F[center] F[f] h₀.choose_spec.2
    (fun t => contDiff_scalarPriceRepresentative hT.le hs w (clampTimeInterval hT.le t))
    (fun t => contDiff_scalarPriceRepresentative hT.le hs y (clampTimeInterval hT.le t))
    ?_ hdef h₁ Int.cast_zero hp hpos incl hi r href hP t
  · intro t z
    have hw := scalarPriceRepresentative_value_deriv_le hT.le hs w (clampTimeInterval hT.le t) z
    have hy := scalarPriceRepresentative_value_deriv_le hT.le hs y (clampTimeInterval hT.le t) z
    have h₁' := le_max_left (b w) (b y)
    have h₂' := le_max_right (b w) (b y)
    exact ⟨hw.1.trans h₁',hw.2.trans h₁',hy.1.trans h₂',hy.2.trans h₂'⟩

end DufetelleMath.MathematicalFinance
