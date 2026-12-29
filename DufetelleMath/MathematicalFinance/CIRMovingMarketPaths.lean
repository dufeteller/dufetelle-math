/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketData
import DufetelleMath.MathematicalFinance.CIRMovingCenterPropagation
import DufetelleMath.MathematicalFinance.CIRMovingCenterTest

/-! Build both moving paths from the market, with the original covariance and the exact change of localization center. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {a₀ a₁ r B ν rate ξ b : ℝ}
  {a ρ : Θ → ℝ → ℝ}
local notation "Reg[" k "," f "]" => HasCIRPriceDerivatives k (fun (_ : ℤ) => (f))
local notation "w" => cirMovingMarketScore b
variable (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)

noncomputable def CIRMovingMarketData.surface (t : Θ) : CIRMovingSurfaceAt a₀ a₁ r where
  a := a t
  ρ := ρ t
  positive := h.positive
  gap := h.gap
  measurable_a := (h.varianceJets.space 0 t).measurable
  measurable_ρ := (h.correlationJets.space 0 t).measurable
  bounds := h.bounds t
  correlation := h.correlation t

noncomputable def CIRMovingMarketData.drifts (j : ℤ) (t : Θ) : CIRMovingDriftAt B where
  D := cirMovingMarketDrift a b t
  c := cirMovingMarketTransport a ρ ν rate ξ t
  score := cirMovingMarketScore b j
  smooth_D := (h.drift b).smooth 0 t
  smooth_c := (h.transport ν rate ξ).smooth 0 t
  measurable_score := ((cirMovingMarketScore_derivatives (Θ := Θ) 0 b).space j t).measurable
  bound_D := hb.drift t
  bound_c := hb.transport t
  bound_score := hb.score j

local notation "s" => h.surface
local notation "d" => h.drifts hb

theorem CIRMovingMarketData.paths (j : ℤ) : HasCIRMovingPricePath s (d j) :=
  ⟨h.varianceJets.time 0,h.correlationJets.time 0,(h.drift b).time 0,
    (h.transport ν rate ξ).time 0,fun _ _ => rfl⟩

theorem CIRMovingMarketData.jets :
    HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ (n+1) :=
  cirMovingCoefficientJets_of_scalar s d h.positive
    (h.varianceJets.of_le (Nat.le_succ (n+1))) h.correlationJets (h.drift b)
    (h.transport ν rate ξ) (cirMovingMarketScore_derivatives (n+1) b)

theorem CIRMovingMarketData.related (j k : ℤ) (t : Θ) :
    CIRMovingRelatedDrifts j k (d j t) (d k t) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun x => ?_⟩
  change w j x = w k x + cirPriceBandScore j x - cirPriceBandScore k x
  unfold cirMovingMarketScore
  ring

end DufetelleMath.MathematicalFinance
