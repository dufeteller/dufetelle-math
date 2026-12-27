/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyPivotSqrtFactor
import DufetelleMath.MathematicalFinance.CIRProductPivotSections
import Foundations.Analysis.ContinuousWeightedHilbertPriceBand
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Strong light-band square-root observations of heavy continuous pivots. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "w" => cirPriceBandWeight j
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "γ₀" => (gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))
local notation "H" => (Lp ℝ 2 γ₀ : Type)
local notation "E" => (Lp H 2 (volume.withDensity (ENNReal.ofReal ∘ w)) : Type)
local notation "P" => (Lp ℝ 2 μ₁ : Type)
local notation "Θ" => Icc (0 : ℝ) T

private theorem continuous_cirHeavyFibrePriceWeight : Continuous w := by
  unfold cirPriceBandWeight
  fun_prop

private theorem positive_cirHeavyFibrePriceWeight (x : ℝ) : 0 < w x := Real.exp_pos _

/-- The factor-square-root observation from a heavy state has light fibre norm
at most the original heavy pivot norm. -/
noncomputable def cirHeavyPivotSqrtFibreObservation : P →L[ℝ] E :=
  (cirProductPivotSections hν hr j false).toContinuousLinearMap.comp (cirHeavyPivotSqrtFactor hν hr j)

/-- The strong time band estimate for `√y u` uses only the heavy pivot norms of
the state and its weak price derivative. -/
theorem exists_cirHeavyPivotContinuousSquareRootFibreBand (hT : 0 ≤ T) (u v : C(Θ,P)) :
    let L := cirHeavyPivotSqrtFibreObservation hν hr j
    let K := weightedHilbertPriceSobolevGraph («H» := H) (continuous_cirHeavyFibrePriceWeight j)
      (positive_cirHeavyFibrePriceWeight j)
    u ⟨0,le_rfl,hT⟩ = 0 → v ⟨0,le_rfl,hT⟩ = 0 →
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), (L (u (clampTimeInterval hT t)),L (v (clampTimeInterval hT t))) ∈ K) →
    ∃ r : C(Θ,C(Icc j (j+1),H)), ‖r‖ ≤ (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*max ‖u‖ ‖v‖ ∧
      ∀ t, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc j (j+1), r t ⟨x,hx⟩ = L (u t) x := by
  intro L K hu₀ hv₀ h
  let _ : IsFiniteMeasure γ₀ := cirFactorEnergyMeasure_finite hν hr false
  let b := Real.exp (-Real.sqrt 2)
  have hb : 0 < b := Real.exp_pos _
  have hB (x : ℝ) (hx : x ∈ Ioc j (j+1)) : b ≤ w x := by
    have hxy : 0 ≤ x-j := sub_nonneg.mpr hx.1.le
    have h1 : x-j ≤ 1 := by linarith only [hx.2]
    have h2 := pow_le_pow_left₀ hxy h1 2
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (by linarith only [h2])))
  have hL (f : P) : ‖L f‖ ≤ ‖f‖ := by
    change ‖cirProductPivotSections hν hr j false (cirHeavyPivotSqrtFactor hν hr j f)‖ ≤ _
    rw [(cirProductPivotSections hν hr j false).norm_map]
    exact ((cirHeavyPivotSqrtFactor hν hr j).le_opNorm f).trans
      ((mul_le_mul_of_nonneg_right (norm_cirHeavyPivotSqrtFactor_le hν hr j) (norm_nonneg f)).trans_eq (one_mul _))
  let U : C(Θ,E) := ⟨fun t => L (u t),L.continuous.comp u.continuous⟩
  let V : C(Θ,E) := ⟨fun t => L (v t),L.continuous.comp v.continuous⟩
  have h₀ : (U ⟨0,le_rfl,hT⟩,V ⟨0,le_rfl,hT⟩) ∈ K := by
    change (L (u ⟨0,le_rfl,hT⟩),L (v ⟨0,le_rfl,hT⟩)) ∈ K
    rw [hu₀,hv₀,map_zero]
    exact K.zero_mem
  have hU : ‖U‖ ≤ ‖u‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (hL (u t)).trans (ContinuousMap.norm_coe_le_norm u t)
  have hV : ‖V‖ ≤ ‖v‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (hL (v t)).trans (ContinuousMap.norm_coe_le_norm v t)
  obtain ⟨r,hrBnd,hrRep⟩ := exists_continuousWeightedHilbertPriceBand
    (continuous_cirHeavyFibrePriceWeight j) (positive_cirHeavyFibrePriceWeight j) hT j b hb hB U V h₀ h
  exact ⟨r,hrBnd.trans (mul_le_mul_of_nonneg_left (max_le_max hU hV) (by positivity)),hrRep⟩

end DufetelleMath.MathematicalFinance
