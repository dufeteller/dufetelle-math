import DufetelleMath.MathematicalFinance.CIRMovingMarginalDerivativeAt
import DufetelleMath.MathematicalFinance.CIRMovingSectionNormalizerDerivative

/-! Differentiation of the normalized moving gamma marginal in the fixed price pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirNormalizedMovingMarginalGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirNormalizedMovingMarginalSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "L" => cirVariableGammaMoment hν hr j heavy 0
local notation "P[" a "," h "]" => (M).comp (cirEnergyGraph_inverseTilt hν hr j heavy a h)

include hr in
/-- The inverse of the exact gamma normalizer has logarithmic slope
`ν/(2*rate+α)` on the nonnegative tilt path. -/
theorem hasDerivAt_cirMovingSectionNormalizer_inv (a : ℝ) (ha : 0 ≤ a) :
    let m (z : ℝ) := (rate/(rate+z/2))^ν
    HasDerivAt (fun z => (m z)⁻¹) ((ν/(2*rate+a))*(m a)⁻¹) a := by
  intro m
  have hm : 0 < m a := Real.rpow_pos_of_pos (div_pos hr (by positivity)) _
  have h := (hasDerivAt_cirMovingSectionNormalizer (ν := ν) hr ha).inv hm.ne'
  refine h.congr_deriv ?_
  change -((-ν/(2*rate+a))*m a)/(m a)^2 = (ν/(2*rate+a))*(m a)⁻¹
  field_simp [hm.ne',show 2*rate+a ≠ 0 by positivity]

/-- The derivative of the normalized observation includes the gamma first
moment and the logarithmic derivative of its mass normalizer. -/
theorem hasDerivWithinAt_cirNormalizedMovingMarginal (a : ℝ) (ha : 0 ≤ a) :
    let m (z : ℝ) := (rate/(rate+z/2))^ν
    let Q (z : ℝ) := if hz : 0 ≤ z then P[z,hz] else P[0,le_rfl]
    HasDerivWithinAt (fun z => (m z)⁻¹ • Q z)
      ((m a)⁻¹ • L (cirInverseTiltGammaSlope ν₀ hr a ha)+
        ((ν/(2*rate+a))*(m a)⁻¹) • P[a,ha]) (Ici 0) a := by
  intro m Q
  have h1 : HasDerivWithinAt (fun z => (m z)⁻¹) ((ν/(2*rate+a))*(m a)⁻¹) (Ici 0) a :=
    (hasDerivAt_cirMovingSectionNormalizer_inv (ν := ν) hr a ha).hasDerivWithinAt
  have h2 : HasDerivWithinAt Q (L (cirInverseTiltGammaSlope ν₀ hr a ha)) (Ici 0) a :=
    hasDerivWithinAt_cirMovingMarginal hν hr j heavy a ha
  have h := h1.fun_smul h2
  have he : Q a = P[a,ha] := dite_eq_left ha
  rw [← he]
  exact h

end DufetelleMath.MathematicalFinance
