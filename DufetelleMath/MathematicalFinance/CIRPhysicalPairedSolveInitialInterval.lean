/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullLightInitialInterval
import DufetelleMath.MathematicalFinance.CIRPhysicalLoadInitialInterval

/-! Causal restriction of the complete light and ranked heavy physical equations. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance pairedIntervalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance pairedIntervalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [∀ b : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j b)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "τ[" s "]" => volume.restrict (Ioc 0 s)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "W[" s "," b "]" => (Lp B[b] ⊤ τ[s] : Type)
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" s "," b "]" => (Lp (H[b] × H[b]) 2 τ[s] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[b] 0)
local notation "G[" s "," b "]" => (zeroTraceTimeGraph (μ := τ[s]) J[b] 0 : Type)

/-- The light solution with a physical flux source restricts to the solution of the matching initial interval equation. -/
theorem cirFullLightPhysicalSolve_initialInterval (htT : t ≤ T)
    (a D c L q : W[T,false]) (a₀ D₀ c₀ L₀ q₀ : W[t,false])
    (ha : (a : ℝ → B[false]) =ᵐ[τ[t]] a₀) (hD : (D : ℝ → B[false]) =ᵐ[τ[t]] D₀)
    (hc : (c : ℝ → B[false]) =ᵐ[τ[t]] c₀) (hL : (L : ℝ → B[false]) =ᵐ[τ[t]] L₀)
    (hq : (q : ℝ → B[false]) =ᵐ[τ[t]] q₀)
    (f : F[T,false]) (g : F[t,false]) (hf : (f : ℝ → H[false] × H[false]) =ᵐ[τ[t]] g)
    (u : G[T,false]) (v : G[t,false]) :
    let A := cirFullLightEvolution hν hr ξ j a D c L q
    let A₀ := cirFullLightEvolution hν hr ξ j a₀ D₀ c₀ L₀ q₀
    Function.Injective A₀ → A u = cirBochnerTranslatedFluxLoad hν hr j false L 0 f 0 →
      A₀ v = cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 g 0 →
      zeroTraceInitialIntervalRestriction htT J[false] u = v := by
  intro A A₀ hInv hu hv
  let R := initialIntervalLpRestriction Y[false] htT
  let F := cirBochnerTranslatedFluxLoad hν hr j false L 0 f 0
  let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 g 0
  have hZero : (fun s => (0 : W[T,false]) s) =ᵐ[τ[t]] (fun s => (0 : W[t,false]) s) := by
    have hμ : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
    filter_upwards [ae_mono hμ (Lp.coeFn_zero (E := B[false]) (p := ⊤) (μ := τ[T])),
      Lp.coeFn_zero (E := B[false]) (p := ⊤) (μ := τ[t])] with s hFull hShort
    exact hFull.trans hShort.symm
  have hF : R F = F₀ := Lp.ext ((initialIntervalLpRestriction_ae htT F).trans
    (cirBochnerTranslatedFluxLoad_ae_initialIntervalRestriction hν hr j false htT 0 L 0 L₀ 0 f g hL hZero hf))
  have hForm := cirFullLightForm_ae_initialIntervalRestriction hν hr ξ j htT a D c L q a₀ D₀ c₀ L₀ q₀ ha hD hc hL hq
  have he := DFunLike.congr_fun (zeroTraceEvolutionOfClass_initialIntervalRestriction htT J[false]
    (cirFullLinearizedBochnerSpatialForm hν hr ξ j a D c L q)
    (cirFullLinearizedBochnerSpatialForm hν hr ξ j a₀ D₀ c₀ L₀ q₀) hForm) u
  change R (A u) = A₀ (zeroTraceInitialIntervalRestriction htT J[false] u) at he
  exact hInv (he.symm.trans ((congrArg R hu).trans (hF.trans hv.symm)))

/-- The ranked heavy equation is causal when the full light states restrict to the same initial interval state. -/
theorem cirHeavyRankedPhysicalSolve_initialInterval (htT : t ≤ T)
    (a D c L σ q : W[T,true]) (a₀ D₀ c₀ L₀ σ₀ q₀ : W[t,true])
    (ha : (a : ℝ → B[true]) =ᵐ[τ[t]] a₀) (hD : (D : ℝ → B[true]) =ᵐ[τ[t]] D₀)
    (hc : (c : ℝ → B[true]) =ᵐ[τ[t]] c₀) (hL : (L : ℝ → B[true]) =ᵐ[τ[t]] L₀)
    (hσ : (σ : ℝ → B[true]) =ᵐ[τ[t]] σ₀)
    (f : F[T,true]) (g : F[t,true]) (hf : (f : ℝ → H[true] × H[true]) =ᵐ[τ[t]] g)
    (u : G[T,false]) (v : G[t,false]) (hu : zeroTraceInitialIntervalRestriction htT J[false] u = v)
    (w : G[T,true]) (z : G[t,true]) :
    let K := cirBochnerTranslatedSpatialForm hν hr ξ j true false a D c L σ q 0
    let K₀ := cirBochnerTranslatedSpatialForm hν hr ξ j true false a₀ D₀ c₀ L₀ σ₀ q₀ 0
    let A := zeroTraceEvolutionOfClass J[true] K
    let A₀ := zeroTraceEvolutionOfClass J[true] K₀
    let F := cirBochnerTranslatedFluxLoad hν hr j true L σ f 0+
      cirFullHeavyProjectedBochnerLoad hν hr j a D c L σ u.val.1
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j true L₀ σ₀ g 0+
      cirFullHeavyProjectedBochnerLoad hν hr j a₀ D₀ c₀ L₀ σ₀ v.val.1
    (K : ℝ → V[true] →L[ℝ] Y[true]) =ᵐ[τ[t]] K₀ →
      Function.Injective A₀ → A w = F → A₀ z = F₀ →
      zeroTraceInitialIntervalRestriction htT J[true] w = z := by
  intro K K₀ A A₀ F F₀ hForm hInv hw hz
  let R := initialIntervalLpRestriction Y[true] htT
  have hValue : (u.val.1 : ℝ → V[false]) =ᵐ[τ[t]] v.val.1 := by
    have he : initialIntervalLpRestriction V[false] htT u.val.1 = v.val.1 :=
      congrArg (fun r : G[t,false] => r.val.1) hu
    exact (initialIntervalLpRestriction_ae htT u.val.1).symm.trans
      (EventuallyEq.of_eq (congrArg (fun r : Lp V[false] 2 τ[t] => (r : ℝ → V[false])) he))
  have hRaw := cirBochnerTranslatedFluxLoad_ae_initialIntervalRestriction hν hr j true htT 0 L σ L₀ σ₀ f g hL hσ hf
  have hRank := cirFullHeavyProjectedBochnerLoad_ae_initialIntervalRestriction hν hr j htT
    a D c L σ a₀ D₀ c₀ L₀ σ₀ u.val.1 v.val.1 ha hD hc hL hValue
  have hF : R F = F₀ := by
    apply Lp.ext
    have hm : τ[t] ≤ τ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
    have hAdd := ae_mono hm (Lp.coeFn_add (cirBochnerTranslatedFluxLoad hν hr j true L σ f 0)
      (cirFullHeavyProjectedBochnerLoad hν hr j a D c L σ u.val.1))
    have hAdd₀ := Lp.coeFn_add (cirBochnerTranslatedFluxLoad hν hr j true L₀ σ₀ g 0)
      (cirFullHeavyProjectedBochnerLoad hν hr j a₀ D₀ c₀ L₀ σ₀ v.val.1)
    filter_upwards [initialIntervalLpRestriction_ae htT F,hRaw,hRank,hAdd,hAdd₀] with s hR hX hY hS hS₀
    exact hR.trans (hS.trans ((congrArg₂ (· + ·) hX hY).trans hS₀.symm))
  have he := DFunLike.congr_fun (zeroTraceEvolutionOfClass_initialIntervalRestriction htT J[true] K K₀ hForm) w
  change R (A w) = A₀ (zeroTraceInitialIntervalRestriction htT J[true] w) at he
  exact hInv (he.symm.trans ((congrArg R hw).trans (hF.trans hz.symm)))

end DufetelleMath.MathematicalFinance
