/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.AdjustedRate

/-!
# Price integration of a one-sided differential inequality
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem integrate_loss (Q : ProbabilityMeasure ℝ) {a b c d : ℝ} {f u r g : ℝ → ℝ}
    (hc : 0 < c) (hf : Integrable f (Q : Measure ℝ)) (hu : Integrable u (Q : Measure ℝ))
    (hr : Integrable r (Q : Measure ℝ)) (hg : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x + c*g x ≤ a + b*u x + r x/d) :
    Integrable g (Q : Measure ℝ) ∧
    (∫ x, f x ∂(Q : Measure ℝ)) + c*(∫ x, g x ∂(Q : Measure ℝ)) ≤
      a + b*(∫ x, u x ∂(Q : Measure ℝ)) + (∫ x, r x ∂(Q : Measure ℝ))/d := by
  have hi := (integrable_const (μ := (Q : Measure ℝ)) a).fun_add (hu.const_mul b)
  have hj := hi.fun_add (hr.div_const d)
  have hk : Integrable g (Q : Measure ℝ) := by
    refine ((hj.sub hf).div_const c).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hp x),le_div_iff₀ hc,Pi.sub_apply]
    linarith only [h x]
  refine ⟨hk,?_⟩
  have hh := integral_mono (hf.fun_add (hk.const_mul c)) hj h
  rw [integral_add hf (hk.const_mul _),integral_const_mul,
    integral_add hi (hr.div_const d),integral_add (integrable_const _) (hu.const_mul _),
    integral_const_mul,integral_div,integral_const,probReal_univ,one_smul] at hh
  exact hh

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (D : Market) (B : Barrier A.P A.U)
  {Q : ℝ → ProbabilityMeasure ℝ} (q : LSV.Interval.PriceDensity D.T Q)
  (v : ι → ℝ) (s : D.Time)

def weightedAt (α b : ℝ) (x : ℝ) := A.weightedLoss (D.temp 2 s,v,x) B α b s.val

def sourceAt (x : ℝ) :=
  s.val^2*(Score.J (D.data A.P) q (s,x))^2*(A.M (D.temp 2 s,v,x)/(A.slice (D.temp 2 s,v,x)).L)

theorem weighted_integral (hp : B.Polynomial) (hw : A.U.mode = .weighted)
    (hs : Score.Good (D.data A.P) q s) {α b C c ε : ℝ}
    (hα : 0 < α) (hν : α < A.P.ν) (hb : 0 < b)
    (hε : 0 < ε) (hc : 2*ε ≤ c) (hd : 2*ε ≤ D.coercivity A.P)
    (hv : ∀ y > 0, B.drift y ≤ C-c*Weighted.R α b y)
    (hi : Integrable (A.sourceAt D q v s) (Q s : Measure ℝ)) :
    Integrable (A.weightedAt D B v s α b) (Q s : Measure ℝ) ∧
    A.meanRate D (Q := Q) v s 2 + ε*(∫ x, A.weightedAt D B v s α b x ∂(Q s : Measure ℝ)) ≤
      C+c+D.mixedCost A.P + D.growthCost A.P α ε*A.cost (Q s) (D.temp 2 s) v +
        (∫ x, A.sourceAt D q v s x ∂(Q s : Measure ℝ))/(4*D.H.lo) := by
  obtain ⟨hf,he⟩ := A.priceRate_integral D B q v s hp hs
  have hz : Measurable (fun x : ℝ => (D.temp 2 s,v,x)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hg : Measurable (A.weightedAt D B v s α b) :=
    ((A.continuous_cost hν hb).measurable.comp hz).add
      (measurable_const.mul ((A.measurable_dissipation B hp).comp hz))
  have hu := (A.cost_integrable (Q s) (D.temp 2 s) v).const_mul 2
  have hh (x : ℝ) := A.weighted_budget D (D.temp 2 s,v,x) B hp hw s.2
    (D.H.bounds s (Ioc_subset_Icc_self s.2) x).1
    (D.bound s (Ioc_subset_Icc_self s.2) x) hα hν hb hε hc hd hv (Score.J (D.data A.P) q (s,x))
  simp_rw [A.ratio_eq] at hh
  have hl := integrate_loss (Q s) hε hf hu hi hg
    (fun x => A.weightedLoss_nonneg _ B hν hb _) hh
  rw [he,integral_const_mul] at hl
  exact hl

theorem absorb_source (hp : B.Polynomial) (hw : A.U.mode = .weighted)
    (hs : Score.Good (D.data A.P) q s) {α b C c ε F : ℝ}
    (hα : 0 < α) (hν : α < A.P.ν) (hb : 0 < b)
    (hε : 0 < ε) (hc : 2*ε ≤ c) (hd : 2*ε ≤ D.coercivity A.P)
    (hv : ∀ y > 0, B.drift y ≤ C-c*Weighted.R α b y)
    (hi : Integrable (A.sourceAt D q v s) (Q s : Measure ℝ))
    (hf : (∫ x, A.sourceAt D q v s x ∂(Q s : Measure ℝ)) ≤ ε*D.H.lo *
      ((∫ x, (A.slice (D.temp 2 s,v,x)).total α b ∂(Q s : Measure ℝ))-1) + F) :
    Integrable (A.weightedAt D B v s α b) (Q s : Measure ℝ) ∧
    A.meanRate D (Q := Q) v s 2 + ε/2*(∫ x, A.weightedAt D B v s α b x ∂(Q s : Measure ℝ)) ≤
      D.growthCost A.P α ε*A.cost (Q s) (D.temp 2 s) v +
        (C+c+D.mixedCost A.P + F/(4*D.H.lo)) := by
  obtain ⟨hl,hh⟩ := A.weighted_integral D B q v s hp hw hs hα hν hb hε hc hd hv hi
  have hr := integral_mono (A.radial_integrable hν hb (Q s) (D.temp 2 s) v) hl
    (fun x => le_add_of_nonneg_right (mul_nonneg (sq_nonneg s.val)
      (A.dissipation_nonneg (D.temp 2 s,v,x) B)))
  have hz : 0 ≤ ∫ x, A.weightedAt D B v s α b x ∂(Q s : Measure ℝ) :=
    integral_nonneg (fun _ => A.weightedLoss_nonneg _ B hν hb _)
  have hlo := D.H.positive
  have hi' : (∫ x, A.sourceAt D q v s x ∂(Q s : Measure ℝ))/(4*D.H.lo) ≤
      ε/2*(∫ x, A.weightedAt D B v s α b x ∂(Q s : Measure ℝ)) + F/(4*D.H.lo) := by
    rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)]
    linarith only [hf,mul_le_mul_of_nonneg_left hr (mul_pos hε hlo).le,
      mul_nonneg (mul_pos hε hlo).le hz,mul_pos hε hlo]
  exact ⟨hl,by linarith only [hh,hi']⟩

end Stage

end
end LSV.Calibration.CIR
