/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTotalEquation
import Foundations.Analysis.MovingPivotPositivity

/-! Trace positivity for the frozen balance of a perturbation about the exact moving reference. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ ε : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (j : ℤ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

open InnerProductSpace
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "Θ" => Icc (0:ℝ) T
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) heavy
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "A[" s "," d "," t "," v "]" => cirMovingFrozenForm hν hr j heavy s ξ d (R-L*t) v
local notation "C[" h "]" => cirMovingReferenceGraph hν hr (j:ℝ) heavy h
local notation "p[" h "]" => cirMovingReferenceOrbit hν hr (j:ℝ) heavy h L
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0

def HasCIRMovingBalancePositivity : Prop :=
  ∀ (_hξ : 0 < ξ) (s : ℝ → CIRMovingSurfaceAt a₀ a₁ r)
    (d : ℝ → CIRMovingDriftAt B) (v : ℝ → CIRMovingIncrementAt ε)
    (_hT₀ : T ≤ T₀) (_he : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε) (g : G)
    (_hEq : ∀ᵐ t ∂τ, ∃ hb : R-L*t ≤ rate/4, IsCIRMovingFrozenBalance (ξ := ξ)
      hν hr j heavy (s t) (d t) (v t) t hb (g.val.1 t) (g.val.2 t)),
    ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp ((R-L*t.val)*z.2/2) + zeroTracePivotTrace hT S g t z

theorem cirMovingFrozenBalance_nonneg :
    HasCIRMovingBalancePositivity (a₀:=a₀) (a₁:=a₁) (r:=r) (B:=B) (ξ:=ξ) (ε:=ε) hν hr hT j heavy := by
  intro hξ s d v hT₀ he g hEq
  have ha : R ≤ rate/4 := (cirMovingPrincipalRadius_range hν hr (s 0).positive
    (((s 0).bounds 0).1.trans ((s 0).bounds 0).2) (s 0).gap).2.le
  have hL : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  let p := p[ha]
  let q (t : ℝ) := (-L/2) • P (p t)
  let A (t : ℝ) := A[s t,d t,t,v t]
  have hp := continuous_cirMovingReferenceOrbit hν hr (j:ℝ) heavy ha L
  have hq : Continuous q := (continuous_const (y := -L/2)).smul ((P).continuous.comp hp)
  have hc (t : ℝ) (ht : 0 ≤ t) : S (p t) =ᵐ[μe] fun z => Real.exp ((R-L*t)*z.2/2) := by
    unfold p
    rw [cirMovingReferenceOrbit_eq hν hr (j:ℝ) heavy ha hL.le ht]
    exact cirMovingReferenceGraph_state hν hr (j:ℝ) heavy _
  have h₀ : ∀ᵐ z ∂μe, 0 ≤ S (p 0) z :=
    (hc 0 le_rfl).mono fun _ hz => (Real.exp_nonneg _).trans_eq hz.symm
  have heq : ∀ᵐ t ∂τ, ∀ z : V, (q t + g.val.2 t) z + A t (p t + g.val.1 t) z = 0 := by
    filter_upwards [hEq,ae_restrict_mem measurableSet_Ioc] with t he' ht
    exact cirMovingFrozenBalance_homogeneous hν hr j heavy (s t) (d t) (v t)
      ht.1.le ha he'.choose _ _ he'.choose_spec
  have hrange : ∀ᵐ t ∂τ, 0 ≤ R-L*t ∧ R-L*t ≤ rate/4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := cirMovingCommonTilt_range (ξ := ξ) (B := B) hν hr (s t) ht.1.le (ht.2.trans hT₀)
    exact ⟨h.1.le,h.2.2.2⟩
  have hm := movingPivotOfPositivity hT S A p q hp hq
    (fun t ht => cirMovingReferenceOrbit_primitive hν hr (j:ℝ) heavy ha hL ht.1)
    g h₀ heq (fun u tr w hw mw hpr htr h₁ hi =>
      cirMovingFrozenForm_nonneg hν hr hT j heavy hξ s d (fun t => R-L*t) v
        hrange he (p 0) u tr hw mw hpr htr h₁ hi)
  intro t
  filter_upwards [hc t.val t.prop.1,hm t] with z hz ht
  exact ht.trans_eq (congrArg (· + zeroTracePivotTrace hT S g t z) hz)

end DufetelleMath.MathematicalFinance
