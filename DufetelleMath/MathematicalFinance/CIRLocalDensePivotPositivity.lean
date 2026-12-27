/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DenseInitialPivotTrace
import Foundations.Analysis.DensePivotPositiveTrace
import DufetelleMath.MathematicalFinance.CIRLocalPivotPositivity

/-! Positivity of the frozen CIR trace for initial data in the full pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalDensePivotGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalDensePivotGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type)
local notation "Φ" => fun a b c L σ q (t : ℝ) => cirLocalSpatialForm hν hr ξ j heavy (a t) (b t) (c t) (L t) (σ t) (q t)

/-- The frozen local CIR inverse propagates nonnegative pivot initial data
as nonnegative continuous density traces at every date. -/
theorem ae_nonneg_cirLocalDenseInitialPivotTrace
    (a b c L σ q : ℝ → B) {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (C : A) (hC : C =ᵐ[τ] Φ a b c L σ q)
    (E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass J C)
    (hS : DenseRange (S : V → H))
    (hG : ∀ᵐ t ∂τ, ∀ u : V, κ*‖u‖^2 ≤ Φ a b c L σ q t u u+k/2*‖S u‖^2)
    (p : H) (hp : ∀ᵐ z ∂μe, 0 ≤ p z) (t : Icc (0 : ℝ) T) :
    ∀ᵐ z ∂μe, 0 ≤ denseInitialPivotTrace hT S C E p t z := by
  have hCg : ∀ᵐ t ∂τ, ∀ u : V, κ*‖u‖^2 ≤ C t u u+k/2*‖S u‖^2 := by
    filter_upwards [hC,hG] with z hz hg u
    change C z = _ at hz
    rw [hz]
    exact hg u
  let R := denseInitialPivotTrace hT S C E
  refine ae_nonneg_pivotTrace_of_denseRange S hS R ?_ ?_ p hp t
  · intro u
    refine ⟨u+cirEnergyNegativePart j heavy u,?_⟩
    rw [map_add,cirEnergyNegativePart_value]
  · intro u₀ hu₀
    have hR := (denseInitialPivotTrace_spec hT hκ hk S hS C E hE hCg).1 u₀
    change R (S u₀) = _ at hR
    rw [hR,homogeneousAffinePivotTrace_apply]
    let g := affineInitialEvolutionCorrection S C E u₀ 0
    let r := affineZeroTracePivot hT S u₀ g
    obtain ⟨u,w,hw,mw,hp',htr,hu,hwe⟩ := exists_wholeVolume_affineTimeGraph_representatives hT S u₀ g
    have ht := (affineInitialEvolutionCorrection_spec hT S C E hE u₀ 0).2.2
    change (∀ᵐ s ∂τ, g.val.2 s+C s (u₀+g.val.1 s) = (0 : F) s) at ht
    have hEq : ∀ᵐ s ∂τ, ∀ v : V, w s v+Φ a b c L σ q s (u s) v = 0 := by
      filter_upwards [ht,hu,hwe,hC,Lp.coeFn_zero Y 2 τ] with s hst hsu hsw hsC hs₀ v
      change C s = _ at hsC
      have he : g.val.2 s+C s (u₀+g.val.1 s) = 0 := hst.trans hs₀
      have he' : g.val.2 s v+C s (u₀+g.val.1 s) v = 0 :=
        congrArg (fun Z : Y => Z v) he
      have ea : w s v = g.val.2 s v := congrArg (fun Z : Y => Z v) hsw
      have eb : Φ a b c L σ q s (u s) v = C s (u₀+g.val.1 s) v := by
        calc
          _ = C s (u s) v := congrArg (fun Q : V →L[ℝ] Y => Q (u s) v) hsC.symm
          _ = _ := congrArg (fun x : V => C s x v) hsu
      exact (congrArg₂ (·+·) ea eb).trans he'
    have hInit : ∀ᵐ z ∂μe, 0 ≤ r ⟨0,left_mem_Icc.mpr hT⟩ z := by
      dsimp only [r]
      rwa [affineZeroTracePivot_initial]
    exact ae_nonneg_cirLocalEvolution_pivotTrace hν hr hT ξ j heavy a b c L σ q hκ.le hk
      u₀ u r hw mw hp' htr hG hEq hInit

end DufetelleMath.MathematicalFinance
