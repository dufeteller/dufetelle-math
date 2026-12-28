/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDensePivotPositivity
import DufetelleMath.MathematicalFinance.CIRCenteredGraphProbability

/-! Positivity and the prescribed marginal for a centered affine CIR solution. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirAffineProbabilityGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAffineProbabilityGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "A" => fun a b c L σ q (t : ℝ) => cirLocalSpatialForm hν hr ξ j heavy (a t) (b t) (c t) (L t) (σ t) (q t)

/-- A zero-trace correction solving the frozen homogeneous affine CIR
equation has a nonnegative total pivot at every date when its initial
pivot is nonnegative. The underlying energy state is nonnegative almost everywhere. -/
theorem ae_nonneg_cirAffineLocalEvolution (a b c L σ q : ℝ → B) {κ k : ℝ}
    (hκ : 0 ≤ κ) (hk : 0 ≤ k) (u₀ : V) (g : G) (hp : ∀ᵐ z ∂μe, 0 ≤ S u₀ z)
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A a b c L σ q t v v+k/2*‖S v‖^2)
    (he : ∀ᵐ t ∂τ, g.val.2 t + A a b c L σ q t (u₀+g.val.1 t) = 0) :
    (∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ affineZeroTracePivot hT S u₀ g t z) ∧
      (∀ᵐ t ∂τ, ∀ᵐ z ∂μe, 0 ≤ S (u₀+g.val.1 t) z) := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let tr := affineZeroTracePivot hT S u₀ g
  obtain ⟨u,w,hw,mw,hPr,hTr,hu,hw'⟩ := exists_wholeVolume_affineTimeGraph_representatives hT S u₀ g
  have hEq : ∀ᵐ t ∂τ, ∀ v : V, w t v + A a b c L σ q t (u t) v = 0 := by
    filter_upwards [he,hu,hw'] with t ht htU htW v
    let form := A a b c L σ q t
    let x := u₀+g.val.1 t
    have hw₀ : w t v = g.val.2 t v := congrArg (fun z : Y => z v) htW
    have hu₀ : form (u t) v = form x v := congrArg (fun y : V => form y v) htU
    have he₀ : (g.val.2 t+form x) v = 0 := (congrArg (fun z : Y => z v) ht).trans (zero_apply v)
    exact (congrArg₂ (·+·) hw₀ hu₀).trans he₀
  have hInit : ∀ᵐ z ∂μe, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z := by
    change ∀ᵐ z ∂μe, 0 ≤ affineZeroTracePivot hT S u₀ g ⟨0,left_mem_Icc.mpr hT⟩ z
    rwa [affineZeroTracePivot_initial]
  have hPos := ae_nonneg_cirLocalEvolution_pivotTrace hν hr hT ξ j heavy a b c L σ q hκ hk
    u₀ u tr hw mw hPr hTr hG hEq hInit
  refine ⟨hPos,?_⟩
  filter_upwards [hTr,hu] with t ht htU
  have heq : tr (clampTimeInterval hT t) = S (u₀+g.val.1 t) := ht.trans (congrArg S htU)
  exact heq ▸ hPos (clampTimeInterval hT t)

include hT in
/-- A centered affine solution with initial relative density one produces,
at almost every time, a probability measure with its prescribed price
marginal. The local frozen equation supplies positivity of the total density. -/
theorem ae_exists_cirAffineLocalEvolution_probability (a b c L σ q : ℝ → B) {κ k : ℝ}
    (hκ : 0 ≤ κ) (hk : 0 ≤ k) (u₀ : V) (g : G) (hOne : S u₀ =ᵐ[μe] (1 : (ℝ × ℝ) → ℝ))
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A a b c L σ q t v v+k/2*‖S v‖^2)
    (he : ∀ᵐ t ∂τ, g.val.2 t + A a b c L σ q t (u₀+g.val.1 t) = 0)
    (hCentered : ∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j heavy (g.val.1 t) = 0)
    (Q : ℝ → Measure ℝ) [∀ t, IsProbabilityMeasure (Q t)]
    (hQ : ∀ t, Q t ≪ volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :
    ∀ᵐ t ∂τ, ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ f =ᵐ[μe] S (g.val.1 t) ∧
      let ρ := ((Q t).prod (gammaMeasure ν rate)).withDensity (fun z => ENNReal.ofReal (1+f z))
      ρ.map Prod.fst = Q t ∧ IsProbabilityMeasure ρ := by
  have hP₀ : ∀ᵐ z ∂μe, 0 ≤ S u₀ z := hOne.mono fun z hz => hz.symm ▸ zero_le_one
  have hPos := (ae_nonneg_cirAffineLocalEvolution hν hr hT ξ j heavy a b c L σ q hκ hk u₀ g hP₀ hG he).2
  filter_upwards [hCentered,hPos] with t ht hP
  let v : cirCenteredGraphSubmodule hν hr j heavy := ⟨g.val.1 t,ht⟩
  have hv : ∀ᵐ z ∂μe, 0 ≤ 1+S v.val z := by
    have hs : S (u₀+g.val.1 t) = S u₀+S (g.val.1 t) := map_add S _ _
    rw [hs] at hP
    filter_upwards [hOne,hP,Lp.coeFn_add (S u₀) (S (g.val.1 t))] with z h₁ h₂ h₃
    change (S u₀+S (g.val.1 t)) z = S u₀ z+S (g.val.1 t) z at h₃
    rwa [h₃,h₁] at h₂
  exact exists_cirCenteredEnergyGraph_probability hν hr j heavy (Q t) (hQ t) v hv

end DufetelleMath.MathematicalFinance
