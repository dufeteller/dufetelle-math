/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankLoad
import DufetelleMath.MathematicalFinance.CIRMovingFormNorm
import DufetelleMath.MathematicalFinance.CIRMovingCurrentPath
import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift

/-! The two normalized source currents in the fixed graph. Conjugation
adds the reverse vertical tilt to the factor test. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis
open private cirFluxPairSourceMap cirFluxPairSourceMap_norm_le from DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift
open private continuous_testPair from DufetelleMath.MathematicalFinance.CIRMovingRankLoad

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (heavy : Bool) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) heavy)]

local notation "μ" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) heavy false
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j:ℝ) heavy (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j:ℝ) heavy d
local notation "W" => cirMovingFactorCorrection hν hr (j:ℝ) heavy
local notation "C" => cirHardyMultiplierBudget ν rate false
local notation "K" => cirMovingVerticalBudget ν rate

noncomputable def cirMovingFluxLoad : H × H →L[ℝ] V →L[ℝ] ℝ :=
  cirFluxPairSourceMap (j:ℝ) heavy (X+U) (Z+W)

noncomputable def cirMovingFluxLoadBudget (ν rate B : ℝ) :=
  let c := cirHardyMultiplierBudget ν rate false
  1 + Real.sqrt (rate/ν)*B*c + (cirMovingVerticalBudget ν rate + c)

theorem cirMovingFluxLoad_apply (f : H × H) (v : V) :
    cirMovingFluxLoad hν hr j heavy d α f v =
      inner ℝ f.1 (X v + U v) + inner ℝ f.2 (Z v + W v) := rfl

theorem norm_cirMovingFluxLoad_le (ha : 0 ≤ α) (hb : α ≤ rate/4) :
    ‖cirMovingFluxLoad hν hr j heavy d α‖ ≤ cirMovingFluxLoadBudget ν rate B := by
  have hm := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j:ℝ) heavy false
  have hw : ‖W‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg M).trans hm) fun v =>
    (norm_cirMovingFactorCorrection_le hν hr (j:ℝ) heavy v).trans ((M).le_of_opNorm_le hm v)
  have hz : ‖Z+W‖ ≤ K + C :=
    (norm_add_le Z W).trans (add_le_add (norm_cirMovingReverseVertical_le hν hr j heavy α ha hb) hw)
  exact (cirFluxPairSourceMap_norm_le (j:ℝ) heavy (X+U) (Z+W)).trans
    (add_le_add (norm_cirMovingHorizontalTest_le hν hr (j:ℝ) heavy d) hz)

section Path
variable {ι : Type*} [TopologicalSpace ι]
    {s : ι → CIRMovingSurfaceAt a₀ a₁ r} {e : ι → CIRMovingDriftAt B}

theorem continuous_cirMovingFluxLoad_apply {a : ι → ℝ} (h : HasCIRMovingPricePath s e)
    (t₀ : ι) (ha : Continuous a) (f : H × H) :
    Continuous (fun t => cirMovingFluxLoad hν hr j heavy (e t) (a t) f) :=
  (continuous_testPair ((continuous_const (y := X)).add
    (continuous_cirMovingPriceCorrection hν hr (j:ℝ) heavy h t₀)) (continuous_const (y := f.1))).add
    (continuous_testPair ((continuous_cirMovingClosedVerticalGradient hν hr (j:ℝ) heavy ha.neg).add
      (continuous_const (y := W))) (continuous_const (y := f.2)))
end Path

end DufetelleMath.MathematicalFinance
