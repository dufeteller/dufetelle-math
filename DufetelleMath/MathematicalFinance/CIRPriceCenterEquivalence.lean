/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction

/-! Equivalence of the physical CIR energy graphs across price centers. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.MathematicalFinance

private theorem cirPriceBandWeight_center_le (j k x : ℝ) :
    cirPriceBandWeight k x ≤ Real.exp |j-k| * cirPriceBandWeight j x := by
  have he : cirPriceBandWeight k x = cirPriceBandWeight j (x+(j-k)) := by
    unfold cirPriceBandWeight
    rw [show x+(j-k)-j = x-k by ring]
  rw [he]
  exact cirPriceBandWeight_translate_le j x (j-k)

/-- The stationary CIR measures at two price centers differ by a bounded
weight, with a factor independent of the factor coordinate. -/
theorem cirEnergyMeasure_center_le {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j k : ℝ) (heavy : Bool) :
    cirEnergyMeasure ν rate k heavy ≤ ENNReal.ofReal (Real.exp |j-k|) • cirEnergyMeasure ν rate j heavy := by
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let η := γ.withDensity (ENNReal.ofReal ∘ σ)
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal (by cases heavy <;> simp [σ] <;> fun_prop)
  let C := ENNReal.ofReal (Real.exp |j-k|)
  let w (i : ℝ) := ENNReal.ofReal ∘ cirPriceBandWeight i
  change (volume.withDensity (w k)).prod η ≤ C • (volume.withDensity (w j)).prod η
  rw [← Measure.prod_smul_left]
  apply Measure.prod_mono _ le_rfl
  rw [← withDensity_smul' C (w j) ENNReal.ofReal_ne_top]
  apply withDensity_mono
  exact ae_of_all _ fun x => by
    change ENNReal.ofReal (cirPriceBandWeight k x) ≤ C*ENNReal.ofReal (cirPriceBandWeight j x)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (cirPriceBandWeight_center_le j k x)

/-- Change the price center by retaining the same physical energy jet. -/
noncomputable def cirClosedEnergyGraph_changeCenter {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j k : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate k heavy) :=
  cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.ofReal_ne_top
    (cirEnergyMeasure_center_le hν hr j k heavy)

/-- The original physical values and both weak jet components persist
under change of price center. -/
theorem cirClosedEnergyGraph_changeCenter_component_ae {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)] (i : Fin 3)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate k heavy) i
        (cirClosedEnergyGraph_changeCenter hν hr j k heavy u) =ᵐ[cirEnergyMeasure ν rate k heavy]
      cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) i u :=
  cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.ofReal_ne_top
    (cirEnergyMeasure_center_le hν hr j k heavy) i u

/-- The change of center has the square-root cost of the measure comparison. -/
theorem cirClosedEnergyGraph_changeCenter_norm_le {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    ‖cirClosedEnergyGraph_changeCenter hν hr j k heavy u‖ ≤ Real.exp (|j-k|/2)*‖u‖ := by
  have h := cirClosedEnergyGraph_restrictMeasure_norm_le ν rate ENNReal.ofReal_ne_top
    (cirEnergyMeasure_center_le hν hr j k heavy) u
  have he : (Real.exp |j-k|)^(1/2 : ℝ) = Real.exp (|j-k|/2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    ring_nf
  simpa only [cirClosedEnergyGraph_changeCenter, ENNReal.toReal_ofReal (Real.exp_nonneg _), he] using h

private theorem cirClosedEnergyGraph_changeCenter_roundtrip {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyGraph_changeCenter hν hr k j heavy
      (cirClosedEnergyGraph_changeCenter hν hr j k heavy u) = u := by
  let μ := cirEnergyMeasure ν rate j heavy
  let τ := cirEnergyMeasure ν rate k heavy
  let hμ := cirEnergyMeasure_center_le hν hr k j heavy
  let hτ := cirEnergyMeasure_center_le hν hr j k heavy
  let P := Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin 3)) (p := 2) ENNReal.ofReal_ne_top hμ
  let Q := Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin 3)) (p := 2) ENNReal.ofReal_ne_top hτ
  apply Subtype.ext
  change P (Q u.val) = u.val
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ (Q u.val)).trans
    ((Measure.absolutelyContinuous_of_le_smul hμ).ae_eq
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hτ u.val))

/-- The closed CIR graphs at two centers describe the same jets. The
continuous inverse changes the price center in the opposite direction. -/
noncomputable def cirClosedEnergyGraph_centerEquiv {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j k : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) ≃L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate k heavy) :=
  ContinuousLinearEquiv.equivOfInverse (cirClosedEnergyGraph_changeCenter hν hr j k heavy)
    (cirClosedEnergyGraph_changeCenter hν hr k j heavy)
    (cirClosedEnergyGraph_changeCenter_roundtrip hν hr j k heavy)
    (cirClosedEnergyGraph_changeCenter_roundtrip hν hr k j heavy)

end DufetelleMath.MathematicalFinance
