import Foundations.Analysis.ContinuousTimeBandProducts
import Foundations.Analysis.TwoWeightLeibnizBudget

/-! Supremum-in-time scalar Sobolev product estimates on the price band. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {T : ℝ} {Band : Type*} [TopologicalSpace Band]
  [CompactSpace Band] [MeasurableSpace Band] [BorelSpace Band] [SecondCountableTopology Band]
  {μ : Measure Band} [IsFiniteMeasure μ]

local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => C(Θ,C(Band,ℝ))
local notation "E" => C(Θ,Lp ℝ 2 μ)

/-- The order-`k` scalar product jet with the time supremum square norm.
Every term chooses the continuous price band norm for the lower of the two orders. -/
noncomputable def continuousScalarPriceJetProduct (s k : ℕ) (u v : ℕ → E) (uBand vBand : ℕ → A) : E :=
  ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) •
    if d < s then continuousTimeBandScalarMul (uBand d) (v (k-d))
    else continuousTimeBandScalarMul (vBand (k-d)) (u d)

/-- On the time supremum levels the only term with the highest order on the
first input uses the undifferentiated second field in the price band supremum norm. -/
theorem norm_continuousScalarPriceJetProduct_le {s k : ℕ} (hk : k ≤ s)
    (u v : ℕ → E) (uBand vBand : ℕ → A) {U V C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hU : ‖u s‖ ≤ U) (hV : ∀ d ≤ k, ‖v d‖ ≤ V)
    (hUband : ∀ d ≤ k, d < s → ‖uBand d‖ ≤ C₀) (hVband : ‖vBand 0‖ ≤ C₁) :
    ‖continuousScalarPriceJetProduct s k u v uBand vBand‖ ≤ (2 : ℝ)^k*max (C₀*V) (C₁*U) := by
  let term (d e : ℕ) : E := if d < s then continuousTimeBandScalarMul (uBand d) (v e)
    else continuousTimeBandScalarMul (vBand e) (u d)
  apply norm_heavyLeibnizSum_le term hk
  · intro d hd hs
    simp only [term,ite_eq_left hs]
    exact (norm_continuousTimeBandScalarMul_le (uBand d) (v (k-d))).trans
      (mul_le_mul (hUband d hd hs) (hV (k-d) (Nat.sub_le _ _)) (norm_nonneg _) hC₀)
  · simp only [term,ite_eq_right (lt_irrefl s)]
    exact (norm_continuousTimeBandScalarMul_le (vBand 0) (u s)).trans
      (mul_le_mul hVband hU (norm_nonneg _) hC₁)

end DufetelleMath.Analysis
