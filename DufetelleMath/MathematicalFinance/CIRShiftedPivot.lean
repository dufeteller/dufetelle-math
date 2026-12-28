/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalFormNegativePartPositivity
import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes
import Foundations.Analysis.AffineTimeGraphPivotBudget
import Foundations.Analysis.ZeroTraceTimeEnergyEmbedding

/-! Nonnegative total density at every date of the light zero-trace evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem shiftedPivotOfAffinePositivity {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {μ : Measure (ℝ × ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (S : V →L[ℝ] Lp ℝ 2 μ) (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (U : V) (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) (hilbertPivotMass S) 0)
    (hOne : ∀ᵐ z ∂μ, S U z = 1)
    (hEq : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : V, g.val.2 t v + A t (U + g.val.1 t) v = 0)
    (positive : ∀ (u : Lp V 2 (volume : Measure ℝ)) (tr : C(Icc (0 : ℝ) T,Lp ℝ 2 μ))
      (w : ℝ → V →L[ℝ] ℝ), MemLp w 2 volume → StronglyMeasurable w →
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), hilbertPivotMass S (u t-U) = ∫ s in 0..t, w s) →
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), tr (clampTimeInterval hT t) = S (u t)) →
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : V, w t v + A t (u t) v = 0) →
      (∀ᵐ z ∂μ, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z) →
      ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂μ, 0 ≤ tr t z) :
    ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂μ, 0 ≤ 1 + (zeroTraceTimeEnergyEmbedding hT S g).val.1 t z := by
  let τ := volume.restrict (Ioc 0 T)
  let E := zeroTraceTimeEnergyEmbedding hT S
  let tr := affineZeroTracePivot hT S U g
  obtain ⟨u,w,hw,mw,hPr,hTr,hu,hw'⟩ :=
    exists_wholeVolume_affineTimeGraph_representatives hT S U g
  have he : ∀ᵐ t ∂τ, ∀ v : V, w t v + A t (u t) v = 0 := by
    filter_upwards [hEq,hu,hw'] with t ht htU htW v
    exact (congrArg₂ (· + ·) (congrArg (fun z : V →L[ℝ] ℝ => z v) htW)
      (congrArg (fun z : V => A t z v) htU)).trans (ht v)
  have hInit : ∀ᵐ z ∂μ, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z := by
    change ∀ᵐ z ∂μ, 0 ≤ affineZeroTracePivot hT S U g ⟨0,left_mem_Icc.mpr hT⟩ z
    rw [affineZeroTracePivot_initial]
    exact hOne.mono fun z hz => zero_le_one.trans_eq hz.symm
  have hPos := positive u tr w hw mw hPr hTr he hInit
  intro t
  filter_upwards [hPos t, hOne, Lp.coeFn_add (S U) ((E g).val.1 t)] with z hz h₁ hsum
  change 0 ≤ (S U + (E g).val.1 t) z at hz
  rwa [hsum, Pi.add_apply, h₁] at hz

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "E" => zeroTraceTimeEnergyEmbedding hT S

include hν hr in
/-- The homogeneous equation for the shifted state preserves the positivity
of the unit initial density, including both endpoints of the interval. -/
theorem ae_nonneg_cirShiftedForm_pivotTrace
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    (U : V) (g : G) (hOne : ∀ᵐ z ∂μ, S U z = 1)
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A t v v + k/2*‖S v‖^2)
    (hEq : ∀ᵐ t ∂τ, ∀ v : V, g.val.2 t v + A t (U + g.val.1 t) v = 0)
    (hLocal : ∀ᵐ t ∂τ, ∀ u : V, let n := cirEnergyNegativePart j false u
      A t u n = -A t n n) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + (E g).val.1 t z := by
  refine shiftedPivotOfAffinePositivity hT S A U g hOne hEq ?_
  intro u tr w hw mw hPr hTr he hInit
  exact ae_nonneg_cirLocalForm_pivotTrace hν hr hT j false A hκ hk U u tr
    hw mw hPr hTr hG he hLocal hInit

local notation "A[" a "," D "," c "," L "," q "]" => fun t : ℝ =>
  cirLocalSpatialForm hν hr ξ j false (a t) (D t) (c t) (L t) 0 (q t)

/-- For the physical light form with zero factor score the negative-part
condition follows from locality of its normalized fluxes. -/
theorem ae_nonneg_cirShiftedLocalEvolution_pivotTrace
    (a D c L q : ℝ → B) {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    (U : V) (g : G) (hOne : ∀ᵐ z ∂μ, S U z = 1)
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A[a,D,c,L,q] t v v + k/2*‖S v‖^2)
    (hEq : ∀ᵐ t ∂τ, ∀ v : V, g.val.2 t v + A[a,D,c,L,q] t (U + g.val.1 t) v = 0) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + (E g).val.1 t z :=
  ae_nonneg_cirShiftedForm_pivotTrace hν hr hT j A[a,D,c,L,q] hκ hk U g hOne hG hEq
    (ae_of_all _ fun t u => cirLocalSpatialForm_negativePart hν hr j false ξ
      (a t) (D t) (c t) (L t) 0 (q t) u)

end DufetelleMath.MathematicalFinance
