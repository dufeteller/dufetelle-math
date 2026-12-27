/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MixedIntegration
import LSV.Calibration.CIR.WeightedUniform

/-!
# Absorb the differentiated correlation term using the inverse-mean estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open LSV.Interval (PriceDensity SectionDerivative)
variable (D : Market) {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity D.T Q)
  (t : Ioi (0:ℝ)) (v : ι → ℝ) (s : D.Time)

theorem mixedAfter_cost (B : Barrier A.P A.U) (hp : B.Polynomial)
    (hw : A.U.mode = .plain) {K : ℝ≥0} (hr : D.Spatial K) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    A.mixedAfter D q t v s x ≤ ε*A.I (t,v,x) B +
      A.P.σ^2/ε*D.slopeCost K*(1+q.score (s,x)^2) := by
  have hn := A.P.positive
  have hm := A.M_pos (t,v,x)
  have he : (A.P.ν*A.inverseRoot t v x)^2 ≤ A.I (t,v,x) B := by
    rw [mul_pow,inverseRoot,inv_pow,sq_sqrt hm.le,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < A.P.ν^2)).mp (A.inverse_cost _ B hp hw)
  have h₁ := mul_le_mul_of_nonneg_left he hε.le
  have h₂ := mul_le_mul_of_nonneg_left
    (D.mixedSlope_bound q hr (Ioc_subset_Icc_self s.2) x) (by positivity : 0 ≤ A.P.σ^2/ε)
  have h₃ : A.mixedAfter D q t v s x ≤ ε*(A.P.ν*A.inverseRoot t v x)^2 +
      A.P.σ^2/ε*(D.mixedSlope q s x)^2 := by
    unfold mixedAfter
    field_simp
    linarith only [sq_nonneg (ε*A.P.ν*A.inverseRoot t v x-A.P.σ*D.mixedSlope q s x)]
  linarith only [h₁,h₂,h₃]

def correctedPrice (x : ℝ) :=
  D.a (s,x)/2*A.X (t,v,x) + A.pricePart t v (D.a (s,x)) x

def transfer (x : ℝ) := A.mixedAfter D q t v s x - A.mixedBefore D t v s x

theorem transfer_integral (hw : A.U.mode = .plain) {K : ℝ≥0} (hr : D.Spatial K)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)))
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ)) :
    Integrable (A.transfer D q t v s) (Q s : Measure ℝ) ∧
    (∫ x, A.transfer D q t v s x ∂(Q s : Measure ℝ)) = 0 := by
  obtain ⟨hb,ha,he⟩ := A.mixed_integral D q t v s hw hr hq hi
  refine ⟨ha.sub hb,?_⟩
  unfold transfer
  rw [integral_sub ha hb,he,sub_self]

end Stage

end
end LSV.Calibration.CIR
