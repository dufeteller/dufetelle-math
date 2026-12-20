import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightRestriction
import Foundations.Analysis.TimeContinuousImageGraphInitialTransport

/-! Simultaneous restriction in time and between the two CIR weights. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirInitialRestrictionWeightEnergyGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirInitialRestrictionWeightEnergySpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j b) 0

/-- The heavy-to-light restriction of a traced physical state commutes with keeping an initial time interval. -/
theorem cirTimeEnergy_restrictHeavy_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (u : timeContinuousImageGraph (ht.trans htT) S[true]) :
    timeContinuousImageGraphInitialRestriction ht htT S[false]
      (cirTimeEnergy_restrictHeavy hν hr j (ht.trans htT) u) =
      cirTimeEnergy_restrictHeavy hν hr j ht (timeContinuousImageGraphInitialRestriction ht htT S[true] u) := by
  unfold cirTimeEnergy_restrictHeavy
  exact timeContinuousImageGraphMap_initialIntervalRestriction ht htT S[true] S[false] _ _ _ u

section Centers

variable {ν₁ rate₁ : ℝ} (hν₁ : 0 < ν₁) (hr₁ : 0 < rate₁) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν₁ rate₁ (i : ℝ) heavy)]

local notation "P[" i "]" => cirClosedEnergyGraph_component ν₁ rate₁ (cirEnergyMeasure ν₁ rate₁ (i : ℝ) heavy) 0

/-- The order of changing the price-band center and restricting the horizon preserves both state coordinates. -/
theorem cirTimeEnergy_changeCenter_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (i k : ℤ) (u : timeContinuousImageGraph (ht.trans htT) P[i]) :
    timeContinuousImageGraphInitialRestriction ht htT P[k]
      (cirTimeEnergy_changeCenter hν₁ hr₁ (ht.trans htT) heavy i k u) =
      cirTimeEnergy_changeCenter hν₁ hr₁ ht heavy i k (timeContinuousImageGraphInitialRestriction ht htT P[i] u) := by
  unfold cirTimeEnergy_changeCenter
  exact timeContinuousImageGraphMap_initialIntervalRestriction ht htT P[i] P[k] _ _ _ u

end Centers

end DufetelleMath.MathematicalFinance
