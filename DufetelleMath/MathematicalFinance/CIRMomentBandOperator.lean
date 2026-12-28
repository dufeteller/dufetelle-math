/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMomentUnitInterval
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Compact

/-! A bounded map from stationary CIR states to continuous moment bands. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirMomentBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMomentBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "I" => Icc j (j+1)
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "M" => cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
local notation "K" => Real.exp (Real.sqrt 2/2)*(Real.sqrt (1+1/ν)+1)

/-- The continuous band restriction of the normalized gamma moment is a
bounded linear observable on the spatial graph at both factor weights. -/
theorem exists_cirNormalizedMomentBandOperator :
    ∃ R : V →L[ℝ] C(I,ℝ), ‖R‖ ≤ K ∧
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, R u ⟨x,hx⟩ = M u x := by
  let F (u : V) := (exists_cirNormalizedMoment_unitBandBound hν hr j heavy u).choose
  have hF (u : V) := (exists_cirNormalizedMoment_unitBandBound hν hr j heavy u).choose_spec
  have hCont (u : V) : Continuous (F u) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hI : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    have he := ((hF u).2.1 (x-1) (x+1)).continuousOn
    rw [uIcc_of_le (by linarith : x-1 ≤ x+1)] at he
    exact he.continuousAt hI
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hwAC : volume ≪ w := withDensity_absolutelyContinuous' (hw.measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hadd (u v : V) : F (u+v) = fun t => F u t+F v t := by
    apply ((hCont (u+v)).ae_eq_iff_eq volume ((hCont u).add (hCont v))).mp
    have hm : (fun t => M (u+v) t) =ᵐ[volume] fun t => M u t+M v t := by
      filter_upwards [hwAC.ae_le (Lp.coeFn_add (M u) (M v))] with x hx
      rw [map_add]
      exact hx
    filter_upwards [(hF (u+v)).1,(hF u).1,(hF v).1,hm] with t h₀ h₁ h₂ h₃
    exact h₀.symm.trans (h₃.trans (congrArg₂ (·+·) h₁ h₂))
  have hsmul (c : ℝ) (u : V) : F (c • u) = fun t => c*(F u t) := by
    apply ((hCont (c • u)).ae_eq_iff_eq volume (continuous_const.mul (hCont u))).mp
    have hm : (fun t => M (c • u) t) =ᵐ[volume] fun t => c*M u t := by
      filter_upwards [hwAC.ae_le (Lp.coeFn_smul c (M u))] with x hx
      rw [map_smul]
      exact hx
    filter_upwards [(hF (c • u)).1,(hF u).1,hm] with t h₀ h₁ h₂
    exact h₀.symm.trans (h₂.trans (congrArg (fun r : ℝ => c*r) h₁))
  let L : V →ₗ[ℝ] C(I,ℝ) :=
    { toFun := fun u => ⟨fun x => F u x,(hCont u).comp continuous_subtype_val⟩
      map_add' u v := by ext x; exact congrFun (hadd u v) x.val
      map_smul' c u := by ext x; exact congrFun (hsmul c u) x.val }
  have hK : 0 ≤ K := by positivity
  have hn (u : V) : ‖L u‖ ≤ K*‖u‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg u))).mpr
    intro x
    change ‖F u x‖ ≤ _
    have h := (hF u).2.2.2 x.val x.property
    let U := cirClosedEnergyGraph_component ν rate μe 0
    let W := cirClosedEnergyGraph_component ν rate μe 1
    have hU : ‖U u‖ ≤ ‖u‖ := (U.le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (norm_cirClosedEnergyGraph_component_op_le 0) (norm_nonneg u)).trans_eq (one_mul _))
    have hW : ‖W u‖ ≤ ‖u‖ := (W.le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (norm_cirClosedEnergyGraph_component_op_le 1) (norm_nonneg u)).trans_eq (one_mul _))
    refine h.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg _)) hW) (Real.exp_nonneg _)).trans_eq ?_)
    ring
  refine ⟨L.mkContinuous K hn,LinearMap.mkContinuous_norm_le _ hK _,?_⟩
  intro u
  exact ((hF u).1).mono (fun x hx _ => hx.symm)

end DufetelleMath.MathematicalFinance
