import DufetelleMath.MathematicalFinance.CIRLocalClassInitialInterval

/-! A frozen physical CIR form is unchanged on every initial subinterval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalInitialInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalInitialInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Θ" n => Icc (0 : ℝ) n
local notation "τ" n => volume.restrict (Ioc (0 : ℝ) n)

local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)

/-- The two local stationary inverses are causal along their actual compact
coefficient paths, with nonincreasing operator norm on initial subintervals. -/
theorem cirLocalPhysicalInverse_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (a b c L σ q : C(Θ T,B)) :
    let inl : C(Θ t,Θ T) := ⟨fun s => ⟨s,s.prop.1,s.prop.2.trans htT⟩,continuous_subtype_val.subtype_mk _⟩
    let full := boundedBochnerTimePath (ht.trans htT)
    let short (f : C(Θ T,B)) := boundedBochnerTimePath ht (f.comp inl)
    let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (full a) (full b) (full c) (full L) (full σ) (full q) 0
    let B₁ := cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (short a) (short b) (short c) (short L) (short σ) (short q) 0
    let A₀ := zeroTraceEvolutionOfClass J B₀
    let A₁ := zeroTraceEvolutionOfClass J B₁
    A₀.IsInvertible → A₁.IsInvertible →
    (zeroTraceInitialIntervalRestriction htT J).comp A₀.inverse =
      A₁.inverse.comp (initialIntervalLpRestriction Y htT) ∧ ‖A₁.inverse‖ ≤ ‖A₀.inverse‖ := by
  intro inl full short B₀ B₁ A₀ A₁ h₀ h₁
  have h := cirLocalBochnerForm_ae_initialIntervalRestriction hν hr ξ j heavy ht htT a b c L σ q
  exact ⟨zeroTraceEvolutionOfClass_inverse_initialIntervalRestriction htT J B₀ B₁ h h₀ h₁,
    norm_zeroTraceEvolutionOfClass_inverse_initialInterval_le htT J B₀ B₁ h h₀ h₁⟩

end DufetelleMath.MathematicalFinance
