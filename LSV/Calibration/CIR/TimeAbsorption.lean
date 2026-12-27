/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedBudget

/-!
# Absorb the signed term in (6.2) under the time score assumption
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
  (m : ℕ) (v : ι → ℝ) (s : D.Time)

variable (B : Barrier A.P A.U)

theorem temporal_cost (hp : B.Polynomial) (hw : A.U.mode = .plain) {δ : ℝ} (hd : 0 < δ)
    {β : ℝ × ℝ → ℝ} (hb : Integrable (fun x => β (s,x)^2) (Q s : Measure ℝ))
    (hf : Integrable (fun x => β (s,x)*A.logMean (D.temp m s) v x) (Q s : Measure ℝ))
    (hi : Integrable (A.plainAt D m v s B) (Q s : Measure ℝ)) :
    s.val^m*(∫ x, β (s,x)*A.logMean (D.temp m s) v x ∂(Q s : Measure ℝ)) ≤
      δ*(∫ x, A.plainAt D m v s B x ∂(Q s : Measure ℝ)) +
      δ*A.P.ν^2*D.T^m*A.totalMean (Q s) (D.temp m s) v +
      (s.val^m*Score.square Q β s)/(δ*A.P.ν^2) := by
  let c := δ*A.P.ν^2*D.T^m
  have hh := ((A.mean_cost (Q s) (D.temp m s) v).1).const_mul c
  have hj := (hi.const_mul δ).fun_add hh
  have hk := (hb.const_mul (s.val^m)).div_const (δ*A.P.ν^2)
  have he := integral_mono (hf.const_mul (s.val^m)) (hj.fun_add hk) (fun x => by
    let w : Inputs ι := (D.temp m s,v,x)
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (A.time_score_cost w B hp hw hd (β (s,x)))) (pow_nonneg s.2.1.le m)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.2.1.le s.2.2 m)
      (mul_nonneg (mul_nonneg hd.le (sq_nonneg A.P.ν)) (A.M_pos w).le)
    have h₃ := mul_nonneg (mul_nonneg hd.le (pow_nonneg s.2.1.le m)) (A.X_nonneg w)
    change s.val^m*(β (s,x)*log (A.M w)) ≤ δ*(s.val^m*(A.X w+A.I w B)) +
      δ*A.P.ν^2*D.T^m*A.M w + (s.val^m*β (s,x)^2)/(δ*A.P.ν^2)
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁,h₂,h₃])
  rw [integral_const_mul,integral_add hj hk,integral_add (hi.const_mul _) hh,
    integral_const_mul,integral_const_mul,integral_div,integral_const_mul] at he
  exact he

theorem temporal_budget (hp : B.Polynomial) (hw : A.U.mode = .plain) {K : ℝ≥0}
    (hr : D.Spatial K) {δ : ℝ} (hd : 0 < δ) (hc : 4*δ ≤ D.coercivity A.P)
    (hm : 2 ≤ m) {α C : ℝ} (hα : 0 < α) (ha : α < min A.P.ν (1/2))
    (hv : ∀ y > 0, B.drift y ≤ C)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)))
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ))
    {β : ℝ × ℝ → ℝ} (hb : Integrable (fun x => β (s,x)^2) (Q s : Measure ℝ))
    (hf : A.Reaction D (D.temp m s) v s (Q s) (fun x => β (s,x)*A.logMean (D.temp m s) v x)) :
    Integrable (A.plainAt D m v s B) (Q s : Measure ℝ) ∧
    A.meanRate D (Q := Q) v s m + δ*(∫ x, A.plainAt D m v s B x ∂(Q s : Measure ℝ)) ≤
      (D.heatFactor A.P m α δ + δ*A.P.ν^2*D.T^m)*A.cost (Q s) (D.temp m s) v +
      (D.plainConstant A.P K m C α δ + D.mixedFactor A.P K δ*(s.val^m*Score.square Q q.score s)
        + (s.val^m*Score.square Q β s)/(δ*A.P.ν^2)) := by
  obtain ⟨hl,hh⟩ := A.signed_budget D q m v s B hp hw hr hd hc hm hα ha hv hq hi hf
  have h₁ := A.temporal_cost D m v s B hp hw hd hb hf.2.1 hl
  have h₂ := mul_le_mul_of_nonneg_left (A.mean_cost (Q s) (D.temp m s) v).2.2
    (add_nonneg (D.heatFactor_nonneg A.P m α hd)
      (mul_nonneg (mul_nonneg hd.le (sq_nonneg A.P.ν)) (pow_nonneg D.pos.le m)))
  exact ⟨hl,by linarith only [h₁,h₂,hh]⟩

end Stage

end
end LSV.Calibration.CIR
