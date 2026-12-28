/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightReference

/-! Actual generator coefficients of the signed equation at a good time. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "F" => cirPhysicalJetSource ν rate 0 T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr 0 false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ 0 false
local notation "Full" => cirFullLinearizedSpatialForm hν hr 0 ξ
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr 0 false (cirBoundedPriceCoefficient 0 g)

/-- The first scalar increment modifies the diffusion and its drift.
The second one modifies the covariance. Both use the same reaction. -/
theorem HasCIRMovingLightReferenceAt.generator (a₀ : ℝ) (q c₀ w p : ℝ → ℝ)
    (F₀ D : ℝ → ℝ) {Q C ε : ℝ} (stationary : Bool) (U u : V) (du : V →L[ℝ] ℝ) (center f : H × H)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0) (hY : S[2] U = 0)
    (hrf : HasCIRMovingLightReferenceAt hν hr ξ 0 a₀ q c₀ F₀ D stationary u du f)
    (hcenter : IsCIRLightCenterAt hν hr ξ 0 a₀ q c₀ stationary center)
    (hpair : IsCIRLightFluxDecomposition hν hr 0 a₀ q c₀
      (fun x => deriv c₀ x + c₀ x * q x) w p u center f)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p)
    (hB : ∀ x, |q x| ≤ Q ∧ |c₀ x| ≤ C ∧ |deriv c₀ x| ≤ C)
    (hs : ∀ x, |w x| ≤ ε ∧ |deriv w x| ≤ ε ∧ |p x| ≤ ε ∧ |deriv p x| ≤ ε) :
    IsCIRGeneratorEquationAt hν hr ξ (fun x => a₀ * (1 + w x)) (fun x => c₀ x * (1 + p x))
      F₀ D (U + u) du := by
  obtain ⟨a,b,c,L,r,ha,hb,hc,hl,hr',hx,hd,hu⟩ := hrf
  have hdef : R[L] center = Loc a b c L 0 r U := by
    cases stationary
    · change center = 0 at hcenter
      rw [hcenter,map_zero]
      exact (hr' U hU hX hY).symm
    · change r = 0 at hr'
      rw [hr']
      exact hcenter U a b c L hU hX hY ha hb hc hl
  have hB' : ∀ x, |q x| ≤ max Q (max C ε) ∧ |c₀ x| ≤ max Q (max C ε) ∧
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
  have ht := IsCIRLightFluxDecomposition.frozen hν hr 0 ξ a₀ q c₀ w p a b c L r U u du center f
    ha hb hc hl hq hc₀ hw hp hB' hU hX hdef hpair hu
  refine ht.elim fun A h => h.elim fun B' h => h.elim fun K h => ?_
  refine ⟨contDiff_const.mul (contDiff_const.add hw),
    hc₀.continuous.mul (continuous_const.add hp.continuous),q,A,B',K,L,r,?_,hd,h.2⟩
  have hw' (x : ℝ) : deriv (fun y => a₀ * (1 + w y)) x = a₀ * deriv w x :=
    ((((hw.differentiable one_ne_zero x).hasDerivAt).const_add 1).const_mul a₀).deriv
  filter_upwards [ha,hb,hc,hl,hx,h.1] with z ha' hb' hc' hl' hx' hh
  refine ⟨hh.1.trans (congrArg (· * (1 + w z.1)) ha'),hh.2.1.trans ?_,
    hh.2.2.trans (congrArg (· * (1 + p z.1)) hc'),hl',hx'⟩
  rw [hw',ha',hb']
  ring

end DufetelleMath.MathematicalFinance
