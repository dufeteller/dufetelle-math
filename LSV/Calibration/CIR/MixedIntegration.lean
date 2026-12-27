/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MixedPrice
import LSV.Calibration.CIR.MeanCost

/-!
# Integration by parts in price for the mixed term in Section 6.1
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

def mixedBefore (x : ℝ) :=
  D.ρ (s,x)*A.P.σ*√(D.a (s,x)/A.M (t,v,x))*A.P.ν*(A.horizontal t v).logM x

def mixedAfter (x : ℝ) :=
  2*A.P.σ*A.P.ν*(D.mixedSlope q s x*A.inverseRoot t v x)

theorem mixed_integral (hw : A.U.mode = .plain) {K : ℝ≥0} (hr : D.Spatial K)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)))
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ)) :
    Integrable (A.mixedBefore D t v s) (Q s : Measure ℝ) ∧
    Integrable (A.mixedAfter D q t v s) (Q s : Measure ℝ) ∧
    (∫ x, A.mixedBefore D t v s x ∂(Q s : Measure ℝ)) =
      ∫ x, A.mixedAfter D q t v s x ∂(Q s : Measure ℝ) := by
  let f (x : ℝ) := -(A.horizontal t v).logM x/2*A.inverseRoot t v x
  have ht := Ioc_subset_Icc_self s.2
  obtain ⟨L,hL⟩ := A.inverseRoot_bound t v
  obtain ⟨R,hR⟩ := A.logM_bound t v hw
  have hm := (A.inverseRoot_continuous t v).aestronglyMeasurable (μ := (Q s : Measure ℝ))
  have hg : Integrable (D.mixedPrice s) (Q s : Measure ℝ) :=
    Integrable.of_bound (D.mixedPrice_lipschitz hr ht).continuous.aestronglyMeasurable
      (√D.H.hi) (ae_of_all _ (D.mixedPrice_bound ht))
  have hl := hg.mul_bdd hm (ae_of_all _ hL)
  have hj := (D.mixedSlope_integrable q hr s.2 hi).mul_bdd hm (ae_of_all _ hL)
  have hk : Integrable (fun x => D.mixedPrice s x*f x) (Q s : Measure ℝ) := by
    have hu := hg.mul_bdd (A.logM_continuous t v hw).aestronglyMeasurable (ae_of_all _ hR)
    refine ((hu.neg.div_const 2).mul_bdd hm (ae_of_all _ hL)).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.neg_apply,f]
    ring
  have he := Score.line_parts q s.2 (D.mixedSlope_section q hr s.2 hq)
    (A.inverseRoot_section t v hw) hl hj hk
  have heq : A.mixedBefore D t v s = fun x =>
      -(2*A.P.σ*A.P.ν)*(D.mixedPrice s x*f x) := by
    funext x
    unfold mixedBefore f inverseRoot Market.mixedPrice
    rw [sqrt_div (D.H.positive.le.trans (D.H.bounds s ht x).1)]
    ring
  rw [heq]
  refine ⟨hk.const_mul _,hj.const_mul _,?_⟩
  unfold mixedAfter
  rw [integral_const_mul,integral_const_mul,he,neg_mul_neg]

end Stage

end
end LSV.Calibration.CIR
