/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightForward
import DufetelleMath.MathematicalFinance.CIRTotalMarginal
import DufetelleMath.MathematicalFinance.CIRLightEvolutionPositivity

/-! Identification of the path marginals with the total shifted light trace. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false
local notation "Full" => cirFullLinearizedSpatialForm hν hr j ξ
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] (hT : 0 < T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Trace" => zeroTraceTimeEnergyEmbedding hT.le S[0]

local notation "I" => Icc (0 : ℝ) T₀
local notation "Traj" => ContinuousMap (↥Θ) (ℝ × ℝ)
local notation "cl" => clampTimeInterval hT.le

/-- The probability realization of the signed evolution has exactly the density
of the shifted solution in the initial price band at every date. -/
theorem HasCIRMovingLightReference.totalLaw (n : ℕ) (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)
    {Q C ε : ℝ} (p : ℝ → ℝ → ℝ) (stationary : Bool) (P : CIRPhysicalJetEquation ν rate j T)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ j a₀ q c stationary p P)
    (w y : ℝ → ℝ → ℝ) (g : G) (center f : F) (hu : P.light g = P.raw f)
    (hw : ∀ t, ContDiff ℝ 1 (w t)) (hy : ∀ t, ContDiff ℝ 1 (y t))
    (hsmall : ∀ t x, |w t x| ≤ ε ∧ |deriv (w t) x| ≤ ε ∧ |y t x| ≤ ε ∧ |deriv (y t) x| ≤ ε)
    (hdef : ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ j a₀ (q 0 t) (c 0 t) stationary (center t))
    (hpair : ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr j a₀ (q 0 t) (c 0 t)
      (cirCovarianceSourceValueJet c q 0 t) (w t) (y t) (g.val.1 t) (center t) (f t))
    (hj : j = 0) (hp : IsCIRRegularReference ν rate T p)
    (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < p t z)
    (incl : Θ → I) (hi : ∀ t, (incl t).val = t.val) (r : I → ℝ → ℝ)
    (href : HasCIRPricingReference ν rate p (fun t => q 0 t.val) (fun t => c 0 t.val) r incl)
    {R : Measure Traj}
    (hR : IsCIRRealizedPath hν hr hT.le ξ a₀ p (fun t => q 0 t.val) (fun t => c 0 t.val)
      r incl (fun t => w t.val) (fun t => y t.val) R) (t : Θ) :
    R.map (fun u => u t) = (cirPriceGammaLaw ν rate (p t.val)).withDensity
      (fun z => ENNReal.ofReal (1 + (Trace g).val.1 t z)) := by
  subst j
  refine hrf.elim fun F₀ h => h.elim fun D h => ?_
  have one := exists_cirClosedEnergyGraph_constant_one hν hr 0 false
  let U := one.choose
  have hU := one.choose_spec.1
  have hX := one.choose_spec.2.1
  have hY := one.choose_spec.2.2
  refine IsCIRRealizedPath.totalMarginal hν hr ξ hT.le hR href hp hpos
    (fun u => hw u.val) (fun u => (hy u.val).continuous) U g hU h.1 h.2.1 ?_ t
  refine (((h.2.2 g f hu).and (hdef.and (hpair.and (cirLightJetFacts hq hc)))).and
    (ae_restrict_mem measurableSet_Ioc)).mono fun u HH => ?_
  have ht := HH.1
  have he : (cl u).val = u := congrArg Subtype.val
    (clampTimeInterval_apply_of_mem hT.le (Ioc_subset_Icc_self HH.2))
  have hiu := (hi (cl u)).trans he
  simp only [hiu, he]
  have hj := ht.2.2.2
  have hp' := (congrArg (fun d => IsCIRLightFluxDecomposition hν hr 0 a₀ (q 0 u) (c 0 u)
    d (w u) (y u) (g.val.1 u) (center u) (f u)) hj.2.2.2).mp ht.2.2.1
  exact HasCIRMovingLightReferenceAt.generator hν hr ξ a₀ (q 0 u) (c 0 u) (w u) (y u)
    (F₀ u) (D u) stationary U (g.val.1 u) (g.val.2 u) (center u) (f u) hU hX hY ht.1 ht.2.1 hp' hj.1 hj.2.1
    (hw u) (hy u) hj.2.2.1 (hsmall u)

end DufetelleMath.MathematicalFinance
