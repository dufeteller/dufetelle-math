/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPriceClasses
import DufetelleMath.MathematicalFinance.CIRMovingMarginalGraph
import Foundations.Analysis.BoundedCompactPath
import DufetelleMath.MathematicalFinance.CIRCollectedScalarUniformInverse

/-! The physical scalar price response has one uniform bound on the
graph and all its initial restrictions, with zero reaction. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirScalarMarginalGraphGroup cirScalarMarginalGraphSpace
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

attribute [local instance] cirScalarMarginalFormGroup

variable (p : CIRMovingScalarData j s d)

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j:ℝ))
local notation "Z" => (Lp ℝ ⊤ w : Type)
local notation "coeff" => cirCollectedScalarPricePath (j:ℝ) p.a p.D p.L 0
local notation "B₁" => cirScalarMarginalSpatialPath hν hr (j:ℝ) coeff

noncomputable def cirMovingScalarBudget (a₀ a₁ B T₀ : ℝ) :=
  let m := a₀/2
  let a := a₁/2
  let c := B+B*a
  let q := 0+B*B
  let k := m+c^2/m+2*q
  max (Real.exp (k*T₀)/(m/2)) (1+(a+c+q)*Real.exp (k*T₀)/(m/2))

def HasCIRMovingScalarInverse (T₀ : ℝ) : Prop :=
  HasUniformOrbitInverse hT J₀ B₁ (cirMovingScalarBudget a₀ a₁ B T₀)

def HasCIRMovingScalarBound (T₀ : ℝ) : Prop :=
  HasBoundedOrbitInverse hT J₀ B₁ (cirMovingScalarBudget a₀ a₁ B T₀)

private theorem scalar_bridge (K : ℝ)
    (h : ∃ E : G₀ ≃L[ℝ] Lp (U →L[ℝ] ℝ) 2 τ,
      E.toContinuousLinearMap = cirScalarMarginalEvolution hν hr (j:ℝ) hT coeff ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ K) :
    HasBoundedOrbitInverse hT J₀ B₁ K := by
  unfold cirScalarMarginalEvolution at h
  exact @hasBoundedOrbitInverse_of_compactPath U
    (W).normedAddCommGroup (W).normedSpace T hT J₀ B₁ K h

theorem cirMovingScalarBound {T₀ : ℝ} (hT₀ : T ≤ T₀) :
    HasCIRMovingScalarBound hν hr j s d hT p T₀ := by
  let t₀ : Θ := ⟨0,le_rfl,hT⟩
  have hb := (d t₀).nonneg
  have ha (z : Θ) : ∀ᵐ x ∂w, a₀ ≤ p.a z x := by
    filter_upwards [p.variance z] with x he
    exact ((s z).bounds x).1.trans_eq he.symm
  have hq (z : Θ) : ‖(0 : C(Θ,Z)) z‖ ≤ 0 := (norm_zero : ‖(0 : Z)‖ = 0).le
  have hex := exists_cirCollectedScalarEvolutionEquiv_uniform_bound hν hr (j:ℝ)
    hT hT₀ p.a p.D p.L 0 (s t₀).positive (s t₀).upper_pos.le hb hb le_rfl
    ha p.upper p.driftBound p.scoreBound hq
  exact scalar_bridge hν hr j s d hT p (cirMovingScalarBudget a₀ a₁ B T₀) hex

noncomputable def CIRMovingScalarData.restrict {t : ℝ} (htT : t ≤ T) :
    let i : Icc (0:ℝ) t → Θ := fun x => ⟨x.1,x.2.1,x.2.2.trans htT⟩
    CIRMovingScalarData j (s ∘ i) (d ∘ i) := by
  let i : C(Icc (0:ℝ) t,Θ) := ⟨fun x => ⟨x.1,x.2.1,x.2.2.trans htT⟩,
    continuous_subtype_val.subtype_mk _⟩
  exact ⟨p.a.comp i,p.D.comp i,p.L.comp i,p.c ∘ i,fun x => p.variance (i x),
    fun x => p.drift (i x),fun x => p.score (i x),fun x => p.cross (i x),
    fun x => p.upper (i x),fun x => p.driftBound (i x),fun x => p.scoreBound (i x)⟩

theorem exists_cirMovingScalarInverse {T₀ : ℝ} (hT₀ : T ≤ T₀) :
    HasCIRMovingScalarInverse hν hr j s d hT p T₀ :=
  hasUniformOrbitInverse_of_restrictions hT J₀ B₁
    (fun ht htT => cirMovingScalarBound hν hr j _ _ ht
      (CIRMovingScalarData.restrict j s d p htT) (htT.trans hT₀))

end DufetelleMath.MathematicalFinance
