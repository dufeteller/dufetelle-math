/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxEstimate
import LSV.Calibration.CIR.PlainHorizon

/-!
# Absorbing the signed price contribution using the dyadic flux test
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
  (m : ℕ) (v : ι → ℝ) (s : D.Time) (B : Barrier A.P A.U)


theorem flux_budget (hp : B.Polynomial) (hw : A.U.mode = .plain) {K : ℝ≥0}
    (hr : D.Spatial K) {δ : ℝ} (hd : 0 < δ) (hc : 4*δ ≤ D.coercivity A.P)
    (hm : 2 ≤ m) {α C : ℝ} (hα : 0 < α) (ha : α < min A.P.ν (1/2))
    (hv : ∀ y > 0, B.drift y ≤ C)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)))
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ))
    (hs : Score.Good (D.data A.P) q s)
    (hj : Integrable (fun x => Score.J (D.data A.P) q (s,x)) (Q s : Measure ℝ))
    {R : ℝ} (he : s.val^m * |∫ x, Score.J (D.data A.P) q (s,x)*
      (A.horizontal (D.temp m s) v).logM x ∂(Q s : Measure ℝ)| ≤
        δ*((∫ x, A.plainAt D m v s B x ∂(Q s : Measure ℝ)) +
          s.val^m * A.totalMean (Q s) (D.temp m s) v) + R) :
    A.meanRate D (Q := Q) v s m + δ*(∫ x, A.plainAt D m v s B x ∂(Q s : Measure ℝ)) ≤
      (D.heatFactor A.P m α δ + δ*D.T^m)*A.cost (Q s) (D.temp m s) v +
      (D.plainConstant A.P K m C α δ + D.mixedFactor A.P K δ*(s.val^m*Score.square Q q.score s)
        + R) := by
  have hf := A.spatial_reaction D q (D.temp m s) v s hw hs hj
  have hh := (A.signed_budget D q m v s B hp hw hr hd hc hm hα ha hv hq hi hf).2
  obtain ⟨_,hn,hb⟩ := A.mean_cost (Q s) (D.temp m s) v
  have hz := mul_le_mul_of_nonneg_left hb
    (add_nonneg (D.heatFactor_nonneg A.P m α hd) (mul_nonneg hd.le (pow_nonneg D.pos.le m)))
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.2.1.le s.2.2 m) hn) hd.le
  have hu (z : ℝ) : s.val^m * -(z/2) ≤ s.val^m * |z| :=
    mul_le_mul_of_nonneg_left (by linarith [neg_le_abs z,abs_nonneg z]) (pow_nonneg s.2.1.le _)
  simp only [spatialReaction,div_mul_eq_mul_div,integral_neg,integral_div] at hh
  have hx := hu (∫ x, Score.J (D.data A.P) q (s,x)*
    (A.horizontal (D.temp m s) v).logM x ∂(Q s : Measure ℝ))
  linarith only [hh,hz,ht,hx,he]
end Stage

end
end LSV.Calibration.CIR
