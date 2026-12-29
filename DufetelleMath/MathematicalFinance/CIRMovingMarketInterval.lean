/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketPaths
import DufetelleMath.MathematicalFinance.CIRMovingMarketContinuity
import DufetelleMath.MathematicalFinance.CIRMovingHigherPhysicalInverse

/-! The physical inverse for a regular market on a given time interval, and restrictions preserving the original coefficient bounds. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r B ν rate ξ b T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "τ₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "ι[" t "]" => cirMovingInitialInclusion t

include hν hr in
theorem CIRMovingMarketData.covariance (j : ℤ) :
    HasCIRMovingCovariance h.surface (h.drifts hb j) ν rate ξ := by
  intro t x
  exact mul_div_cancel_left₀ _
    (Real.sqrt_pos.mpr (div_pos hr (zero_lt_one.trans hν))).ne'

include h in
theorem CIRMovingMarketData.initial (t : Θ) :
    CIRMovingMarketData n (a ∘ ι[t]) (ρ ∘ ι[t]) a₀ a₁ r := by
  have he : Continuous (ι[t]) := continuous_subtype_val.subtype_mk _
  exact ⟨h.positive,h.gap,fun x => h.bounds (ι[t] x),fun x => h.correlation (ι[t] x),
    h.varianceJets.time_comp he,h.correlationJets.time_comp he⟩

include hb in
theorem CIRMovingMarketBounds.initial (t : Θ) :
    CIRMovingMarketBounds (a ∘ ι[t]) (ρ ∘ ι[t]) b ν rate ξ B :=
  ⟨fun x => hb.drift (ι[t] x),fun x => hb.transport (ι[t] x),hb.score⟩

def HasCIRMovingMarketInverse (ht : T ≤ τ₀) : Prop :=
  letI : ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false) :=
    fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j false
  letI : ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true) :=
    fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j true
  HasCIRMovingHigherPhysicalInverse hν hr h.surface (h.drifts hb) ht n

theorem cirMovingMarketInverse (ht : T ≤ τ₀) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (A A' : C(Θ,U)) (ha : ∀ t x, A t x = a t x) (hd : ∀ t x, A' t x = deriv (a t) x) :
    HasCIRMovingMarketInverse hν hr h hb ht := by
  obtain ⟨G,hG⟩ := exists_cirMovingContinuousDrift A A' ha hd b
  let : ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false) :=
    fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j false
  let : ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true) :=
    fun j => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j true
  exact cirMoving_higherPhysicalInverse hν hr h.surface (h.drifts hb) hT ht hξ
    (h.paths hb) (CIRMovingMarketData.covariance hν hr h hb) (h.related hb)
    A G ha (fun _ => hG) (h.jets hb)

end DufetelleMath.MathematicalFinance
