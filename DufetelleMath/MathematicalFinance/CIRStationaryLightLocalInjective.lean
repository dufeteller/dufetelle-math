/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! Injectivity of the historical light local operator from the stationary Gårding bound. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirStationaryLightLocalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirStationaryLightLocalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (Lp (V →L[ℝ] ℝ) 2 τ : Type)
local notation "P" => cirPriceCoefficientLiftWeight hν hr j false
local notation "vscore" => cirStationaryVerticalTestScoreClass (rate := rate) hν j false

/-- The unprojected light operator used to match the two stationary weights
is injective under the ordinary local Gårding bound along the price path. -/
theorem injective_cirStationaryLightLocalPath (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L q : C(Θ,B₀)) {κ β M : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β) (hM : 1 ≤ M)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M)
    (hG : ∀ t (u : V), κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j false
      (P (a t)) (P (D t)) (P (c t)) (P (L t)) vscore (P (q t)) u u+β*‖S u‖^2) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    Function.Injective (zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j false false
      (lift a) (lift D) (lift c) (lift L) 0 (lift q) 0)) := by
  intro lift
  let p := cirBochnerPriceCoefficientWeight hν hr j false hT
  let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j false hT
  let A (f : C(Θ,B₀) → W) (s : W) := zeroTraceEvolutionOfClass J
    (cirBochnerTranslatedSpatialForm hν hr ξ j false false (f a) (f D) (f c) (f L) s (f q) 0)
  have hA : (A p σ).IsInvertible :=
    (cirStationaryLocalPricePathInverse_uniform_bound hν hr ξ j false hT hT₀ a D c L q hκ hβ hM hb hL hq hG).1
  have hP : p = lift := funext (cirBochnerPriceCoefficientWeight_light hν hr j hT)
  have hσ : σ = 0 := cirStationaryVerticalBochnerTestScore_light_eq_zero (rate := rate) hν j hT
  have hEq : A p σ = A lift (0 : W) :=
    (congrArg (fun r : C(Θ,B₀) → W => A r σ) hP).trans (congrArg (A lift) hσ)
  exact Eq.mp (congrArg (fun E : G →L[ℝ] Y => Function.Injective E) hEq) hA.injective

end DufetelleMath.MathematicalFinance
