/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import Foundations.Analysis.InitialIntervalClassEvolution

/-! Causality of the complete light CIR evolution and its inverse. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullLightInitialIntervalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullLightInitialIntervalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W[" s "]" => (Lp B ⊤ τ[s] : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "form" => fun {s : ℝ} => cirFullLinearizedBochnerSpatialForm (T := s) hν hr ξ j
local notation "evolution" => fun {s : ℝ} => cirFullLightEvolution (T := s) hν hr ξ j

/-- The factor-marginal extension commutes with restriction to a shorter
physical interval. Both spatial forms have the same representative there. -/
theorem cirFullLightForm_ae_initialIntervalRestriction (htT : t ≤ T)
    (a D c L q : W[T]) (a₀ D₀ c₀ L₀ q₀ : W[t])
    (ha : (a : ℝ → B) =ᵐ[τ[t]] a₀) (hD : (D : ℝ → B) =ᵐ[τ[t]] D₀) (hc : (c : ℝ → B) =ᵐ[τ[t]] c₀)
    (hL : (L : ℝ → B) =ᵐ[τ[t]] L₀) (hq : (q : ℝ → B) =ᵐ[τ[t]] q₀) :
    (form a D c L q : ℝ → V →L[ℝ] Y) =ᵐ[τ[t]] form a₀ D₀ c₀ L₀ q₀ := by
  have hm : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  have hFull := ae_mono hm (cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a D c L q)
  have hShort := cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a₀ D₀ c₀ L₀ q₀
  filter_upwards [hFull,hShort,ha,hD,hc,hL,hq] with s hF hS ha' hD' hc' hL' hq'
  have he : cirFullLinearizedSpatialForm hν hr j ξ (a s) (D s) (c s) (L s) (q s) =
      cirFullLinearizedSpatialForm hν hr j ξ (a₀ s) (D₀ s) (c₀ s) (L₀ s) (q₀ s) := by
    rw [ha',hD',hc',hL',hq']
  exact hF.trans (he.trans hS.symm)

/-- The complete light physical solution on an initial interval depends
only on the coefficients and source there. Restricting the interval does
not increase the inverse norm. -/
theorem cirFullLightEvolution_inverse_initialIntervalRestriction (htT : t ≤ T)
    (a D c L q : W[T]) (a₀ D₀ c₀ L₀ q₀ : W[t])
    (ha : (a : ℝ → B) =ᵐ[τ[t]] a₀) (hD : (D : ℝ → B) =ᵐ[τ[t]] D₀) (hc : (c : ℝ → B) =ᵐ[τ[t]] c₀)
    (hL : (L : ℝ → B) =ᵐ[τ[t]] L₀) (hq : (q : ℝ → B) =ᵐ[τ[t]] q₀) :
    let A := evolution a D c L q
    let B₀ := evolution a₀ D₀ c₀ L₀ q₀
    A.IsInvertible → B₀.IsInvertible →
    (zeroTraceInitialIntervalRestriction htT J).comp A.inverse =
      B₀.inverse.comp (initialIntervalLpRestriction Y htT) ∧ ‖B₀.inverse‖ ≤ ‖A.inverse‖ := by
  intro A B₀ hA hB
  have h := cirFullLightForm_ae_initialIntervalRestriction hν hr ξ j htT a D c L q a₀ D₀ c₀ L₀ q₀ ha hD hc hL hq
  exact ⟨zeroTraceEvolutionOfClass_inverse_initialIntervalRestriction htT J (form a D c L q)
    (form a₀ D₀ c₀ L₀ q₀) h hA hB,
    norm_zeroTraceEvolutionOfClass_inverse_initialInterval_le htT J (form a D c L q)
      (form a₀ D₀ c₀ L₀ q₀) h hA hB⟩

end DufetelleMath.MathematicalFinance
