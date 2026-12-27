/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorMomentTracePriceDerivative
import Foundations.Analysis.PhysicalWeakBandTraceLift

/-! Continuity of the physical gamma moment in the price-band supremum norm. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirContinuousFactorBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirContinuousFactorBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => cirPriceBandWeight j
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "I" => Icc j (j+1)

/-- The factor-moment trace is continuous in the price-band supremum norm.
The estimate depends on the state and first price derivative graph norms. -/
theorem exists_cirContinuousFactorMomentBand (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u v : G)
    (hD : HasDerivAt (fun d => cirZeroTracePriceShift hν hr j heavy d u) v 0) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
    let K := 2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹*(Real.sqrt 2*Real.sqrt (∫ y, (ψ y)^2 ∂γ))
    ∃ B : C(Icc (0 : ℝ) T,C(I,ℝ)), B ⟨0,le_rfl,hT.le⟩ = 0 ∧ ‖B‖ ≤ K*max ‖u‖ ‖v‖ ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ∀ hx : x ∈ I, B (clampTimeInterval hT.le t) ⟨x,hx⟩ = M (u.val.1 t) x := by
  intro M K
  let E := Real.sqrt 2*Real.sqrt (∫ y, (ψ y)^2 ∂γ)
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  let b := Real.exp (-Real.sqrt 2)
  have hB (x : ℝ) (hx : x ∈ Ioc j (j+1)) : b ≤ w x := by
    have h₀x : 0 ≤ x-j := sub_nonneg.mpr hx.1.le
    have h₁x : x-j ≤ 1 := by linarith only [hx.2]
    rw [show b = Real.exp (-Real.sqrt 2) from rfl,cirPriceBandWeight,Real.exp_le_exp,neg_le_neg_iff]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (x-j),mul_le_mul_of_nonneg_right h₁x h₀x,h₁x])
  exact @exists_physicalWeakBandTrace T hT.le w hw hp j b (Real.exp_pos _) hB E ‖u‖ ‖v‖ (by positivity)
    (fun t => M (u.val.1 t)) (fun t => M (v.val.1 t))
    (@exists_cirContinuousFactorMomentDerivativePair ν rate T hν hr j heavy _ hT ψ hψ u v hD)

end DufetelleMath.MathematicalFinance
