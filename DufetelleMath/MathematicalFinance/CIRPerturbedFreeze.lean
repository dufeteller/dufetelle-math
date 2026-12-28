/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFreezeReference
import DufetelleMath.MathematicalFinance.CIRFrozenExtraCurrent
import DufetelleMath.MathematicalFinance.CIRExtraField

/-! Freezing the perturbed evolution with a common margin for all light bands. -/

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

/-- The extra currents have one joint tolerance independent of the band. -/
def IsCIRExtraTolerance (ν rate K κ δ : ℝ) : Prop :=
  cirJointCurrentBudget ν rate K*δ + cirJointCurrentBudget ν rate K*δ ≤ κ/2/2 ∧
  cirPerturbedVerticalFluxConstant ν rate*δ ≤ κ/2/2/2

include hν hr in
theorem exists_cirExtraTolerance {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ IsCIRExtraTolerance ν rate K κ δ := by
  obtain ⟨ε,he,hJ⟩ := exists_cirJointCurrentTolerance ν rate hK (half_pos hκ)
  have hν₀ : 0 ≤ ν := zero_le_one.trans hν.le
  let C := cirPerturbedVerticalFluxConstant ν rate
  have hc : 0 < C := by unfold C cirPerturbedVerticalFluxConstant; positivity
  let d := κ/2/2/2 / C
  have hd : 0 < d := by unfold d; positivity
  have h := mul_le_mul_of_nonneg_left (min_le_left ε d) (cirJointCurrentBudget_nonneg ν rate hK)
  exact ⟨min ε d, lt_min he hd,(add_le_add h h).trans hJ,
    (mul_le_mul_of_nonneg_left (min_le_right ε d) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')⟩

/-- The correction to the total flux uses a single additional smallness
condition on the fields and preserves one eighth of the original margin. -/
theorem HasCIRLightReferenceAt.perturbed (a₀ : ℝ) (q c₀ w p : ℝ → ℝ)
    {Q C κ β ε δ : ℝ} (stationary : Bool) (U u : V) (du : V →L[ℝ] ℝ) (center f extra : H × H)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0) (hY : S[2] U = 0)
    (hrf : HasCIRLightReferenceAt hν hr ξ j a₀ q c₀ κ β stationary u du f)
    (hcenter : IsCIRLightCenterAt hν hr ξ j a₀ q c₀ stationary center)
    (hpair : IsCIRLightFluxDecomposition hν hr j a₀ q c₀
      (fun x => deriv c₀ x + c₀ x * q x) w p u center (f+extra))
    (hex : HasCIRExtraFieldAt hν hr j δ (U+u) extra)
    (ht : IsCIRExtraTolerance ν rate (cirLightProfileBudget a₀ Q C) κ δ)
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ j a₀ Q C κ ε)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p)
    (hB : ∀ x, |q x| ≤ Q ∧ |c₀ x| ≤ C ∧ |deriv c₀ x| ≤ C)
    (hs : ∀ x, |w x| ≤ ε ∧ |deriv w x| ≤ ε ∧ |p x| ≤ ε ∧ |deriv p x| ≤ ε) :
    HasCIRPerturbedEvolutionAt (ν := ν) (rate := rate) j (κ/2/2/2) β U u du := by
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
  have hb₀ : ∀ x, |q x| ≤ max Q (max C ε) ∧ |c₀ x| ≤ max Q (max C ε) ∧
      |deriv c₀ x| ≤ max Q (max C ε) ∧ |w x| ≤ max Q (max C ε) ∧
      |deriv w x| ≤ max Q (max C ε) ∧ |p x| ≤ max Q (max C ε) ∧
      |deriv p x| ≤ max Q (max C ε) := by
    intro x
    obtain ⟨hq',hc',hd⟩ := hB x
    obtain ⟨hw',hdw,hp',hdp⟩ := hs x
    have hC : C ≤ max Q (max C ε) := (le_max_left _ _).trans (le_max_right _ _)
    have hε : ε ≤ max Q (max C ε) := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨hq'.trans (le_max_left _ _),hc'.trans hC,hd.trans hC,hw'.trans hε,hdw.trans hε,
      hp'.trans hε,hdp.trans hε⟩
  have henv : ∀ x, |w x| ≤ 5*ε ∧ |deriv w x| ≤ 7*ε ∧ |p x| ≤ 5*ε := by
    intro x
    obtain ⟨hw',hdw,hp',_⟩ := hs x
    have h₅ : ε ≤ 5*ε := by linarith only [he]
    exact ⟨hw'.trans h₅,hdw.trans (by linarith only [he]),hp'.trans h₅⟩
  obtain ⟨a',b',c',hcoeff,hEq⟩ := cirFrozenLightEquation_withExtra hν hr j ξ a₀ q c₀ w p
    a b c L r U u du center f extra ha hb hc hl hq hc₀ hw hp hb₀ hU hX hdef hpair hu
  have hA := cirFrozenLight_garding hν hr j ξ a b c L r a' b' c' w p
    (cirLightProfileBudget_nonneg a₀ Q C) he.le he.le hbase hL henv hcoeff htol hG
  exact HasCIRExtraFieldAt.evolution hν hr ξ j a' b' c' L r U u du extra hex hA hL ht.1 ht.2 hEq

end DufetelleMath.MathematicalFinance
