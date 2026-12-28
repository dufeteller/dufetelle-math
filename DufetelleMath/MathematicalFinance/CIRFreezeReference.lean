/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightTolerance

/-! From the reference equation and signed sources to the frozen evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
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

/-- At the stationary center the defect represents the local form on
one. In the compensated case the center source is the zero pair. -/
def IsCIRLightCenterAt (a : ℝ) (q c : ℝ → ℝ) (stationary : Bool) (center : H × H) : Prop :=
  if stationary then ∀ (U : V) (b e k L : B),
    (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 → S[2] U = 0 →
    (∀ᵐ z ∂μ, b z = a) → (∀ᵐ z ∂μ, e z = a/2 * (1 + q z.1)) →
    (∀ᵐ z ∂μ, k z = c z.1) → (∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) →
    R[L] center = Loc b e k L 0 0 U
  else center = 0

/-- On a common band and at a good date the only smallness condition
is the prescribed uniform bound on the two scalar increments and their
price derivatives. -/
theorem HasCIRLightReferenceAt.freeze (a₀ : ℝ) (q c₀ w p : ℝ → ℝ)
    {Q C κ β ε : ℝ} (stationary : Bool) (U u : V) (du : V →L[ℝ] ℝ) (center f : H × H)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0) (hY : S[2] U = 0)
    (hrf : HasCIRLightReferenceAt hν hr ξ j a₀ q c₀ κ β stationary u du f)
    (hcenter : IsCIRLightCenterAt hν hr ξ j a₀ q c₀ stationary center)
    (hpair : IsCIRLightFluxDecomposition hν hr j a₀ q c₀
      (fun x => deriv c₀ x + c₀ x * q x) w p u center f)
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ j a₀ Q C κ ε)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p)
    (hB : ∀ x, |q x| ≤ Q ∧ |c₀ x| ≤ C ∧ |deriv c₀ x| ≤ C)
    (hs : ∀ x, |w x| ≤ ε ∧ |deriv w x| ≤ ε ∧ |p x| ≤ ε ∧ |deriv p x| ≤ ε) :
    HasCIRFrozenEvolutionAt hν hr ξ j κ β U u du := by
  obtain ⟨a,b,c,L,r,ha,hb,hc,hl,hr',hu,hG⟩ := hrf
  have hdef : R[L] center = Loc a b c L 0 r U := by
    cases stationary
    · change center = 0 at hcenter
      rw [hcenter,map_zero]
      exact (hr' U hU hX hY).symm
    · change r = 0 at hr'
      rw [hr']
      exact hcenter U a b c L hU hX hY ha hb hc hl
  obtain ⟨hbase,hL⟩ := norm_cirLightProfile_le (ν := ν) (rate := rate) j a₀ Q C q c₀ a b c L
    (fun x => (hB x).1) (fun x => (hB x).2.1) ha hb hc hl
  refine hasCIRFrozenEvolutionAt_of_signed_load hν hr ξ j a₀ q c₀ w p a b c L r U u du center f
    ha hb hc hl hq hc₀ hw hp (N := max Q (max C ε)) ?_ hU hX hdef hpair hu
    (cirLightProfileBudget_nonneg a₀ Q C) he.le he.le hbase hL ?_ htol hG
  · intro x
    obtain ⟨hq',hc',hd⟩ := hB x
    obtain ⟨hw',hdw,hp',hdp⟩ := hs x
    have hC : C ≤ max Q (max C ε) := (le_max_left _ _).trans (le_max_right _ _)
    have hε : ε ≤ max Q (max C ε) := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨hq'.trans (le_max_left _ _),hc'.trans hC,hd.trans hC,hw'.trans hε,hdw.trans hε,
      hp'.trans hε,hdp.trans hε⟩
  · intro x
    obtain ⟨hw',hdw,hp',_⟩ := hs x
    have h₅ : ε ≤ 5*ε := by linarith only [he]
    exact ⟨hw'.trans h₅,hdw.trans (by linarith only [he]),hp'.trans h₅⟩

end DufetelleMath.MathematicalFinance
