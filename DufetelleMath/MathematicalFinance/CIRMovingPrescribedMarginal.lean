/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarginalGraph
import Foundations.Analysis.DampedGraphUniqueness

/-! Identification of a prescribed scalar marginal using the moving
test equation on the full light space. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
attribute [local instance] cirScalarMarginalFixedGroup cirScalarMarginalFixedSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "W" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "Q" => cirConstantMarginalProjection hν hr (j : ℝ) false
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "b" => cirMovingMarginalDamping hν hr a₀ a₁ r B ξ
local notation "U" => (W : Type)
local notation "J₀" => cirScalarMarginalMass hν hr (j:ℝ)
local notation "G₀" => zeroTraceTimeGraph (μ := τ) J₀ 0
local notation "C" => (L/2) • P
local notation "M" => (cirClosedEnergyMarginal hν hr (j:ℝ) false).comp (W).subtypeL

local notation "Obs" => IsCIRMovingMarginalGraph hν hr j s hT hT'

/-- The compensated penalized equation has one exact scalar row. -/
def IsCIRMovingDampedRow (u : G) (l : G₀) : Prop :=
  ∀ᵐ t ∂τ, ∀ v : U, (u.val.2 t + A (π₀ t) (u.val.1 t)) (D (π₀ t) v.val) =
    l.val.2 t v + b (π₀ t) * inner ℝ (l.val.1 t) v

def HasCIRMovingDampedRow : Prop :=
  ∀ (u : G) (l : G₀), Obs u l → IsCIRMovingDampedRow hν hr j s d hT hT' u l

private theorem scalar_row {x y z p q l : ℝ} (he : y = z+p) (hl : l = x+z)
    (hq : q = p) : x + y = l + q := by rw [he,hl,hq,add_assoc]

theorem cirMovingDampedRow (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingDampedRow hν hr j s d hT hT' := by
  intro u l h
  filter_upwards [h] with t ht
  intro v
  let t' := π₀ t
  have he := cirMovingExtendedLightForm_constantTest hν hr j (s t') (d t')
    t'.2.1 (t'.2.2.trans hT') (hc t') (u.val.1 t) v
  exact scalar_row (x := u.val.2 t (D t' v.val)) he (ht.2 v)
    (congrArg (fun z : U => b t' * inner ℝ z v) ht.1)

def HasCIRMovingPrescribedMarginal : Prop :=
  ∀ (u : G) (l : G₀), IsCIRMovingDampedRow hν hr j s d hT hT' u l → Obs u l

theorem cirMovingPrescribedMarginal (hξ : 0 < ξ) (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingPrescribedMarginal hν hr j s d hT hT' := by
  let _ : CompleteSpace U := completeSpace_cirConstantMarginalGraph hν hr (j:ℝ) false
  intro u l h
  have hex := exists_cirMovingMarginalGraph hν hr j s hT hT'
  let m := Classical.choose hex u
  have hm : Obs u m := Classical.choose_spec hex u
  have he := cirMovingDampedRow hν hr j s d hT hT' hc u m hm
  have hp (t : Θ) : 0 ≤ b t := cirMovingMarginalDamping_nonneg hν hr j (s t) (d t)
    t.2.1 (t.2.2.trans hT') hξ
  have hj : ∀ p q : U, J₀ p q = inner ℝ (S p.val) (S q.val) :=
    fun p q => (cirConstantMarginalGraph_light_mass_eq hν hr (j:ℝ) p q).symm
  have hd := submoduleDampingUniqueness hT S W J₀
    (cirConstantMarginalGraph_state_injective hν hr (j:ℝ) false) hj (fun t => b t)
    (continuous_cirMovingMarginalDamping hν hr s hT') hp
  have hl : m = l := by
    apply hd m l
    filter_upwards [he,h] with t ht ht'
    exact fun v => (ht v).symm.trans (ht' v)
  exact hl ▸ hm

end DufetelleMath.MathematicalFinance
