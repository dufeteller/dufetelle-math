/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CentralWork

/-!
# The signed inequality (6.2) with constants independent of the time score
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

def totalMean (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ) :=
  ∫ x, A.M (t,v,x) ∂(Q : Measure ℝ)

theorem mean_cost (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ) :
    Integrable (fun x => A.M (t,v,x)) (Q : Measure ℝ) ∧
    0 ≤ A.totalMean Q t v ∧ A.totalMean Q t v ≤ A.cost Q t v := by
  have hh (x : ℝ) : A.M (t,v,x) ≤ 2*A.potential (t,v,x) :=
    (le_add_of_nonneg_left zero_le_one).trans (A.potential_controls_mean _)
  have hc := (A.cost_integrable Q t v).const_mul 2
  have hm : Continuous (fun x => A.M (t,v,x)) :=
    A.M_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hi := hc.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (A.M_pos _).le]
    exact hh x)
  exact ⟨hi,integral_nonneg (fun _ => (A.M_pos _).le),
    (integral_mono hi hc hh).trans_eq (integral_const_mul _ _)⟩

variable (B : Barrier A.P A.U)

def plainAt (x : ℝ) := s.val^m*A.plainFisher B (D.temp m s,v,x)

theorem signed_budget (hp : B.Polynomial) (hw : A.U.mode = .plain) {K : ℝ≥0}
    (hr : D.Spatial K) {δ : ℝ} (hd : 0 < δ) (hc : 4*δ ≤ D.coercivity A.P)
    (hm : 2 ≤ m) {α C : ℝ} (hα : 0 < α) (ha : α < min A.P.ν (1/2))
    (hv : ∀ y > 0, B.drift y ≤ C)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)))
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ))
    {f : ℝ → ℝ} (hf : A.Reaction D (D.temp m s) v s (Q s) f) :
    Integrable (A.plainAt D m v s B) (Q s : Measure ℝ) ∧
    A.meanRate D (Q := Q) v s m + 2*δ*(∫ x, A.plainAt D m v s B x ∂(Q s : Measure ℝ)) ≤
      D.plainConstant A.P K m C α δ + D.heatFactor A.P m α δ*A.totalMean (Q s) (D.temp m s) v +
      D.mixedFactor A.P K δ*s.val^m*Score.square Q q.score s +
      s.val^m*(∫ x, f x ∂(Q s : Measure ℝ)) := by
  have hz : Measurable (fun x : ℝ => (D.temp m s,v,x)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have mg : Measurable (A.plainAt D m v s B) :=
    measurable_const.mul ((A.measurable_X.add (A.measurable_I B hp)).comp hz)
  have hg (x : ℝ) : 0 ≤ A.plainAt D m v s B x :=
    mul_nonneg (pow_nonneg s.2.1.le _) (A.plainFisher_nonneg B _)
  obtain ⟨hj,he⟩ := A.centralRate_integral D q m v s hw hr hq hi hf
  have h := integrate_loss (Q s) (mul_pos two_pos hd) hj
    (A.mean_cost (Q s) (D.temp m s) v).1 (hi.const_mul (D.mixedFactor A.P K δ*s.val^m))
    (a := D.plainConstant A.P K m C α δ) (b := D.heatFactor A.P m α δ) (d := 1) mg hg
    (fun x => by rw [div_one]; exact A.centralRate_bound D q m v s B hp hw hr hd hc hm hα ha hv x)
  rw [he,div_one,integral_const_mul] at h
  refine ⟨h.1,?_⟩
  unfold totalMean Score.square
  linarith only [h.2]

end Stage

end
end LSV.Calibration.CIR
