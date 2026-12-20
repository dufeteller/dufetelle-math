import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceBand

/-! Square-time continuous-price observations of the stationary CIR states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirSqrtFibreBochnerBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirSqrtFibreBochnerBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {Time : Type*} [MeasurableSpace Time] (τ : Measure Time)
  {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "L" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "B" => C(Icc j (j+1),Lp ℝ 2 γ)
local notation "M" => (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*
  max (Real.sqrt (2*(if heavy then ν+1 else ν)/rate + 4/rate^2)) (Real.sqrt (ν/rate))

/-- The factor-square-root observation sends a square-integrable energy path to a
square-integrable path of continuous price-band fields, with the same uniform band budget. -/
theorem exists_cirSquareRootFibreBochnerBandOperator :
    ∃ T : Lp V 2 τ →L[ℝ] Lp B 2 τ, ‖T‖ ≤ M ∧
      ∀ u, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc j (j+1), T u t ⟨x,hx⟩ = S (L (u t)) x := by
  obtain ⟨A,hA,hRep⟩ := exists_cirSquareRootFibrePriceBandOperator hν hr j heavy
  let T := A.compLpL 2 τ
  refine ⟨T,(A.norm_compLpL_le (p := 2) (μ := τ)).trans hA,fun u => ?_⟩
  filter_upwards [A.coeFn_compLpL u] with t ht
  change T u t = A (u t) at ht
  rw [ht]
  exact hRep (u t)

end DufetelleMath.MathematicalFinance
