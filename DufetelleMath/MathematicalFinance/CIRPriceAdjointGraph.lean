import DufetelleMath.MathematicalFinance.CIRPriceMultiplier
import DufetelleMath.MathematicalFinance.CIRPriceShiftTranspose
import Foundations.Analysis.FixedPivotEmbedding

/-! The actual graph map transposing a price shift through the fixed CIR pivot. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem norm_cirPriceShiftWeight_le (j h x : ℝ) : ‖cirPriceShiftWeight j h x‖ ≤ Real.exp |h| := by
  have hp : 0 ≤ cirPriceShiftWeight j h x := div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hp]
  exact (cirPriceShiftWeight_bounds j h x).2

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- Opposite translation followed by the localization density multiplier
acts on compact tests and on their closed CIR energy graph. -/
noncomputable def cirClosedEnergyGraph_priceShiftAdjoint : V →L[ℝ] V :=
  (cirClosedEnergyGraph_mulPrice hν hr j heavy (cirPriceShiftWeight j h)
    (contDiff_cirPriceShiftWeight j h) (norm_cirPriceShiftWeight_le j h)
    (norm_deriv_cirPriceShiftWeight_le j h)).comp
      (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j (-h) heavy)

/-- The adjoint shift has a uniform bound in the localization center and
allows all compact-test pairings to extend to the closed energy graph. -/
theorem cirClosedEnergyGraph_priceShiftAdjoint_norm_le (v : V) :
    ‖cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy v‖ ≤
      ((3*Real.exp |h|+Real.sqrt (rate/ν)*Real.sqrt (2*(if heavy then ν+1 else ν)/rate+4/rate^2)*
        (Real.exp |h| * |h|))*Real.exp (|h|/2))*‖v‖ := by
  let v' := cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j (-h) heavy v
  let C := 3*Real.exp |h|+Real.sqrt (rate/ν)*Real.sqrt (2*(if heavy then ν+1 else ν)/rate+4/rate^2)*
    (Real.exp |h| * |h|)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hv : ‖v'‖ ≤ Real.exp (|h|/2)*‖v‖ := by
    simpa only [v',abs_neg] using
      cirClosedEnergyGraph_priceShift_norm_le (lt_trans zero_lt_one hν) hr j (-h) heavy v
  change ‖_‖ ≤ (C*Real.exp (|h|/2))*‖v‖
  rw [mul_assoc]
  exact (cirClosedEnergyGraph_mulPrice_norm_le hν hr j heavy (cirPriceShiftWeight j h)
    (contDiff_cirPriceShiftWeight j h) (norm_cirPriceShiftWeight_le j h)
    (norm_deriv_cirPriceShiftWeight_le j h) v').trans (mul_le_mul_of_nonneg_left hv hC)

/-- The state component of the adjoint shift is the oppositely translated
state times the exact density ratio. -/
theorem cirClosedEnergyGraph_priceShiftAdjoint_state_ae (v : V) :
    S (cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy v) =ᵐ[μ]
      fun z => cirPriceShiftWeight j h z.1*S v (z.1-h,z.2) := by
  let hv := lt_trans zero_lt_one hν
  let v' := cirClosedEnergyGraph_priceShift hv hr j (-h) heavy v
  filter_upwards [cirClosedEnergyGraph_mulPrice_component_ae hν hr j heavy (cirPriceShiftWeight j h)
    (contDiff_cirPriceShiftWeight j h) (norm_cirPriceShiftWeight_le j h)
    (norm_deriv_cirPriceShiftWeight_le j h) v' 0,
    cirClosedEnergyGraph_priceShift_component_ae hv hr j (-h) heavy 0 v] with z hz hv'
  change S (cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy v) z =
    cirPriceShiftWeight j h z.1*S v' z at hz
  change S v' z = S v (z.1+ -h,z.2) at hv'
  rw [hz,hv',← sub_eq_add_neg]

/-- The graph adjoint transposes the price shift in the physical pivot mass. -/
theorem hilbertPivotMass_cirPriceShift (u v : V) :
    hilbertPivotMass S (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j h heavy u) v =
      hilbertPivotMass S u (cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy v) := by
  let hv := lt_trans zero_lt_one hν
  let U := cirClosedEnergyGraph_priceShift hv hr j h heavy
  let W := cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy
  rw [hilbertPivotMass_apply,hilbertPivotMass_apply,L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  calc
    (∫ z, S (U u) z*S v z ∂μ) = ∫ z, S u (z.1+h,z.2)*S v z ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_priceShift_component_ae hv hr j h heavy 0 u] with z hz
      change S (U u) z = _ at hz
      rw [hz]
    _ = ∫ z, S u z*(cirPriceShiftWeight j h z.1*S v (z.1-h,z.2)) ∂μ :=
      cirEnergy_integral_priceShift hv hr j h heavy (S u) (S v)
    _ = ∫ z, S u z*S (W v) z ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_priceShiftAdjoint_state_ae hν hr j h heavy v] with z hz
      change S (W v) z = _ at hz
      rw [hz]

/-- Precomposition with the adjoint test shift acts on physical dual sources. -/
noncomputable def cirClosedEnergyGraph_priceShiftDual :
    (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V V ℝ).flip (cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy)

/-- The mass and the two price shift maps commute as operators on the
closed physical graph and its dual. -/
theorem hilbertPivotMass_comp_cirPriceShift :
    (hilbertPivotMass S).comp (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j h heavy) =
      (cirClosedEnergyGraph_priceShiftDual hν hr j h heavy).comp (hilbertPivotMass S) := by
  ext u v : 2
  exact hilbertPivotMass_cirPriceShift hν hr j h heavy u v

end

end DufetelleMath.MathematicalFinance
