/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankMoments

/-! Known rank-one forcing in the heavy pivot from a light CIR state. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The rank-one currents at the heavy weight only require the two
gamma moments of the light state. -/
noncomputable def cirLightToHeavyRankForcing {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j true))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j true))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j true))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖c z‖ ≤ C) :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false) →L[ℝ]
      Lp ℝ 2 (cirEnergyMeasure ν rate j true) :=
  let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
  let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1
  let d := cirRankOneFactorLift hν hr j true false
  let i := cirRankOneFactorLift hν hr j true true
  (boundedRealLpMultiplier ha hA).comp (d.comp kx) +
    (boundedRealLpMultiplier hb hB).comp (i.comp k) +
    (boundedRealLpMultiplier hc hC).comp (d.comp k)

/-- The heavy forcing remains controlled by the light price derivative
and light state mass. Its three coefficients have explicit moment costs. -/
theorem cirLightToHeavyRankForcing_norm_le {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j true))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j true))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j true))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j true, ‖c z‖ ≤ C)
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let S := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0 u
    let X := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 1 u
    let d := Real.sqrt (1+(ν+1)/rate)
    let i := Real.sqrt (ν/(ν-1)+ν/rate)
    ‖cirLightToHeavyRankForcing hν hr j ha hb hc hA hB hC u‖ ≤
      A*d*‖X‖+(B*i+C*d)*Real.sqrt (1+1/ν)*‖S‖ := by
  intro S X d i
  let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
  let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
  let D := cirRankOneFactorLift hν hr j true false
  let I := cirRankOneFactorLift hν hr j true true
  let mA := boundedRealLpMultiplier (p := 2) ha hA
  let mB := boundedRealLpMultiplier (p := 2) hb hB
  let mC := boundedRealLpMultiplier (p := 2) hc hC
  have hM := cirClosedEnergyNormalizedMoments_norm_le hν hr j false u
  have hDx := (cirRankOneFactorLift_heavy_norm_le hν hr j false kx).trans
    (mul_le_mul_of_nonneg_left hM.2 (Real.sqrt_nonneg _))
  have hD := (cirRankOneFactorLift_heavy_norm_le hν hr j false k).trans
    (mul_le_mul_of_nonneg_left hM.1 (Real.sqrt_nonneg _))
  have hI := (cirRankOneFactorLift_heavy_norm_le hν hr j true k).trans
    (mul_le_mul_of_nonneg_left hM.1 (Real.sqrt_nonneg _))
  have hA' := (mA.le_opNorm (D kx)).trans
    (mul_le_mul (norm_boundedRealLpMultiplier_le (p := 2) ha hA₀ hA) hDx (norm_nonneg _) hA₀)
  have hB' := (mB.le_opNorm (I k)).trans
    (mul_le_mul (norm_boundedRealLpMultiplier_le (p := 2) hb hB₀ hB) hI (norm_nonneg _) hB₀)
  have hC' := (mC.le_opNorm (D k)).trans
    (mul_le_mul (norm_boundedRealLpMultiplier_le (p := 2) hc hC₀ hC) hD (norm_nonneg _) hC₀)
  change ‖mA (D kx)+mB (I k)+mC (D k)‖ ≤ _
  calc
    _ ≤ ‖mA (D kx)‖+‖mB (I k)‖+‖mC (D k)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ A*(d*‖X‖)+B*(i*(Real.sqrt (1+1/ν)*‖S‖))+C*(d*(Real.sqrt (1+1/ν)*‖S‖)) :=
      add_le_add (add_le_add hA' hB') hC'
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
