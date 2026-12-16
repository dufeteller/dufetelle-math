import DufetelleMath.MathematicalFinance.CIRPriceShiftStrongContinuity
import Foundations.Analysis.BochnerStrongOperatorLimit
import DufetelleMath.MathematicalFinance.CIRPriceShiftMoments

/-! Strong price translation of physical CIR graph states and their Bochner classes. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirStrongShiftGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirStrongShiftGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)

/-- Price translation is strongly continuous on the closed physical graph. -/
theorem tendsto_cirClosedEnergyGraph_priceShift_zero (u : V) :
    Tendsto (fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy u)
      (𝓝 0) (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := tendsto_cirPriceShiftLp_zero (lt_trans zero_lt_one hν) hr j heavy u.val
  rw [tendsto_iff_dist_tendsto_zero] at h
  exact h

/-- The restriction of the price shift to zero gamma marginal is also
strongly continuous in the spatial energy. -/
theorem tendsto_cirCenteredGraph_priceShift_zero (u : Vc) :
    Tendsto (fun d : ℝ => cirCenteredGraph_priceShift hν hr j d heavy u) (𝓝 0) (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := tendsto_cirClosedEnergyGraph_priceShift_zero hν hr j heavy u.val
  rw [tendsto_iff_dist_tendsto_zero] at h
  exact h

/-- Strong continuity of the physical shift persists in the Bochner
square-integrable state coordinate. -/
theorem tendsto_cirBochnerGraph_priceShift_zero {T : ℝ}
    (u : Lp V 2 (volume.restrict (Ioc 0 T))) :
    let τ := volume.restrict (Ioc 0 T)
    Tendsto (fun d : ℝ => (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy).compLpL 2 τ u)
      (𝓝 0) (𝓝 u) := by
  intro τ
  let P (d : ℝ) := cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy
  let I := ContinuousLinearMap.id ℝ V
  have hSmall : ∀ᶠ d : ℝ in 𝓝 0, |d| < 1 :=
    (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.eventually
      (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hB : ∀ᶠ d in 𝓝 0, ‖P d‖ ≤ Real.exp 1 := by
    filter_upwards [hSmall] with d hd
    apply (P d).opNorm_le_bound (Real.exp_nonneg _)
    intro v
    exact (cirClosedEnergyGraph_priceShift_norm_le (lt_trans zero_lt_one hν) hr j d heavy v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _))
  have hP := tendsto_compLpL_of_pointwise P I u hB
    (tendsto_cirClosedEnergyGraph_priceShift_zero hν hr j heavy)
  have hI : I.compLpL 2 τ u = u := Lp.ext (I.coeFn_compLpL u)
  rwa [hI] at hP

end

end DufetelleMath.MathematicalFinance
