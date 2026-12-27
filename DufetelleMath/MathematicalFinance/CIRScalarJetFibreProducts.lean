/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedScalarFibreBandProducts
import DufetelleMath.MathematicalFinance.CIRLocalScalarPriceTimeProduct

/-! Products of scalar jet coordinates with continuous or square-integrable CIR fibres. -/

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

attribute [local instance] weightedBandGraphGroup weightedBandGraphSpace scalarPriceTimeGroup scalarPriceTimeSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μe" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I" => Icc (j : ℝ) (j+1)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (1+y))
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "H₀" => (Lp ℝ 2 ((gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) : Type)

local notation "μ_I" => volume.comap (Subtype.val : I → ℝ)
local notation "C_I" => (Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2)

attribute [local instance] isFiniteMeasure_cirUnitPriceBand

local notation "hw" => continuous_cirScalarPriceWeight j
local notation "hp" => cirScalarPriceWeight_pos j
local notation "Y[" h "," n "]" => cirUniformScalarPriceTimeSpace h n
local notation "N[" h "," n "," z "]" => cirScalarTimeJetNorm (s := n) h z

private theorem productCoordinateBudget (hT : 0 ≤ T) (s : ℕ) (z : Y[hT,s]) :
    ‖z.val j‖ ≤ N[hT,s,z] :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero z.val j

/-- The heavy highest-order mixed product accepts scalar data measured initially in the smooth weighted pivot. -/
def HasCIRHeavyScalarJetProduct (hT : 0 ≤ T) (s : ℕ) : Prop :=
    let K := (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*
      max (Real.sqrt (2*(ν+1)/rate+4/rate^2)) (Real.sqrt (ν/rate))
    ∃ B : V →L[ℝ] C(I,H),
      (∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, B u ⟨x,hx⟩ =
        cirProductPivotSections hν hr j true (cirClosedEnergyGraph_hardyMul hν hr j true false u) x) ∧
      ∀ (z : Y[hT,s]) (i : Fin (s+1)) (u : Lp V 2 τ),
        let b := boundedBochnerTimePath hT (weightedScalarPriceTimeJet_trace hw hp hT s (z.val j) i)
        let bI := (cirUnitPriceBandRestriction (X := ℝ) (j : ℝ)).compLpL ⊤ τ b
        ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μ_I) (X := H)).flip bI (B.compLpL 2 τ u)‖ ≤
          C_I*N[hT,s,z]*(K*‖u‖)

/-- Every strong scalar coordinate through order s acts on the heavy energy fibre. -/
theorem exists_cirHeavyScalarJetProduct (hT : 0 ≤ T) (s : ℕ) :
    HasCIRHeavyScalarJetProduct hν hr j hT s := by
  unfold HasCIRHeavyScalarJetProduct
  intro K
  have h := exists_cirHeavyWeightedScalarFibreBandProduct (T := T) hν hr (j : ℝ)
  unfold HasCIRHeavyWeightedScalarFibreProduct at h
  dsimp only at h
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro z i u b bI
  have hb : ‖b‖ ≤ N[hT,s,z] :=
    (norm_boundedBochnerTimePath_le hT _).trans
      ((norm_weightedScalarPriceTimeJet_trace_le hw hp hT s (z.val j) i).trans
        (productCoordinateBudget j hT s z))
  have hk : 0 ≤ K := by dsimp only [K]; positivity
  exact (h.choose_spec.2 b u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_nonneg hk (norm_nonneg u)))

/-- The light highest-order mixed product accepts the weighted square-time scalar jet. -/
def HasCIRLightScalarJetProduct (hT : 0 < T) (s : ℕ) : Prop :=
  ∀ (u v : G), HasDerivAt (fun d => cirZeroTracePriceShift hν hr j true d u) v 0 →
    let K := (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*(Real.sqrt 2*max ‖u‖ ‖v‖)
    ∃ r : C(Θ,C(I,H₀)), ‖r‖ ≤ K ∧
      (∀ t, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, r t ⟨x,hx⟩ =
        cirHeavyPivotSqrtFibreObservation hν hr j (zeroTracePivotTrace hT.le S u t) x) ∧
      ∀ (z : Y[hT.le,s]) (i : Fin (s+2)),
        let b := weightedScalarPriceTimeJet_bochner hw hp hT.le s (z.val j) i
        let bI := (cirUnitPriceBandRestriction (X := ℝ) (j : ℝ)).compLpL 2 τ b
        ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μ_I) (X := H₀)) (boundedBochnerTimePath hT.le r) bI‖ ≤ K*(C_I*N[hT.le,s,z])

/-- The extra square-time derivative at order s + 1 acts on the light fibre using the heavy trace. -/
theorem exists_cirLightScalarJetProduct (hT : 0 < T) (s : ℕ) :
    HasCIRLightScalarJetProduct hν hr j hT s := by
  intro u v hD K
  have h := exists_cirLightWeightedScalarFibreBandProduct hν hr (j : ℝ) hT u v hD
  dsimp only at h
  refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,?_⟩
  intro z i b bI
  have hb : ‖b‖ ≤ N[hT.le,s,z] :=
    (norm_weightedScalarPriceTimeJet_bochner_le hw hp hT.le s (z.val j) i).trans
      (productCoordinateBudget j hT.le s z)
  have hk : 0 ≤ K := by dsimp only [K]; positivity
  exact (h.choose_spec.2.2 b).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hk)

/-- Through light order s + 1 and heavy order s, the same scalar jet supplies
both families of top-order mixed terms on the unit price band at center j. -/
theorem cirScalarJetFibreProducts (hT : 0 < T) (s : ℕ) :
    HasCIRHeavyScalarJetProduct hν hr j hT.le s ∧ HasCIRLightScalarJetProduct hν hr j hT s :=
  ⟨exists_cirHeavyScalarJetProduct hν hr j hT.le s, exists_cirLightScalarJetProduct hν hr j hT s⟩

end DufetelleMath.MathematicalFinance
