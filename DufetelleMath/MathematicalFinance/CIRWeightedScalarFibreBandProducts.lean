/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedBandMixedProducts
import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceBand
import DufetelleMath.MathematicalFinance.CIRHeavyPriceOrbitFibreBand
import DufetelleMath.MathematicalFinance.CIRUnitPriceBandRestriction

/-! Top price-order mixed products from weighted scalar data. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance weightedBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance weightedBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μe" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I" => Icc j (j+1)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (1+y))
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "H₀" => (Lp ℝ 2 ((gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) : Type)

local notation "μₓ" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ_I" => volume.comap (Subtype.val : I → ℝ)
local notation "C_I" => (Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2)

attribute [local instance] isFiniteMeasure_cirUnitPriceBand

/-- The heavy highest-order mixed product accepts scalar data measured initially in the smooth weighted pivot. -/
def HasCIRHeavyWeightedScalarFibreProduct : Prop :=
    let K := (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*
      max (Real.sqrt (2*(ν+1)/rate+4/rate^2)) (Real.sqrt (ν/rate))
    ∃ B : V →L[ℝ] C(I,H),
      (∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, B u ⟨x,hx⟩ =
        cirProductPivotSections hν hr j true (cirClosedEnergyGraph_hardyMul hν hr j true false u) x) ∧
      ∀ (b : Lp (Lp ℝ 2 μₓ) ⊤ τ) (u : Lp V 2 τ),
        let bI := (cirUnitPriceBandRestriction (X := ℝ) j).compLpL ⊤ τ b
        ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μ_I) (X := H)).flip bI (B.compLpL 2 τ u)‖ ≤
          C_I*‖b‖*(K*‖u‖)

/-- At the heavy level scalar traces act on the Hardy-controlled energy fibres. -/
theorem exists_cirHeavyWeightedScalarFibreBandProduct :
    HasCIRHeavyWeightedScalarFibreProduct (T := T) hν hr j := by
  unfold HasCIRHeavyWeightedScalarFibreProduct
  intro K
  have h := exists_cirSquareRootFibrePriceBandOperator (ν := ν) (rate := rate) hν hr j true
  let B := h.choose
  refine ⟨B,h.choose_spec.2,fun b u => ?_⟩
  have hB' : ‖B‖ ≤ K := h.choose_spec.1
  exact (norm_cirWeightedBandMixedProduct_flip_le j τ B u b).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB' (norm_nonneg u))
      (mul_nonneg (by positivity) (norm_nonneg b)))

/-- The light highest-order mixed product accepts the weighted square-time scalar jet. -/
def HasCIRLightWeightedScalarFibreProduct (hT : 0 < T) : Prop :=
  ∀ (u v : G), HasDerivAt (fun d => cirZeroTracePriceShift hν hr j true d u) v 0 →
    let K := (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*(Real.sqrt 2*max ‖u‖ ‖v‖)
    ∃ r : C(Θ,C(I,H₀)), ‖r‖ ≤ K ∧
      (∀ t, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, r t ⟨x,hx⟩ =
        cirHeavyPivotSqrtFibreObservation hν hr j (zeroTracePivotTrace hT.le S u t) x) ∧
      ∀ b : Lp (Lp ℝ 2 μₓ) 2 τ,
        let bI := (cirUnitPriceBandRestriction (X := ℝ) j).compLpL 2 τ b
        ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μ_I) (X := H₀)) (boundedBochnerTimePath hT.le r) bI‖ ≤ K*(C_I*‖b‖)

/-- At the light level the scalar top derivative acts on a continuous heavy trace. -/
theorem exists_cirLightWeightedScalarFibreBandProduct (hT : 0 < T) :
    HasCIRLightWeightedScalarFibreProduct hν hr j hT := by
  intro u v hD K
  have h := exists_cirHeavyPriceOrbitContinuousSquareRootFibreBand (T := T) hν hr j hT u v hD
  let r := h.choose
  refine ⟨r,h.choose_spec.1,h.choose_spec.2,fun b => ?_⟩
  have hrB' : ‖r‖ ≤ K := h.choose_spec.1
  exact (norm_cirWeightedBandMixedProduct_le j hT.le r b).trans
    (mul_le_mul_of_nonneg_right hrB' (mul_nonneg (by positivity) (norm_nonneg b)))

end DufetelleMath.MathematicalFinance
