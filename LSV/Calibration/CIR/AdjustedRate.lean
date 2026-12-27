/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DissipationMeasurable
import LSV.Calibration.CIR.PriceParts

/-!
# The correction in the weighted rate has zero price average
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

open LSV.Interval (PriceDensity)
variable (D : Market) (B : Barrier A.P A.U) {Q : ℝ → ProbabilityMeasure ℝ}
  (q : PriceDensity D.T Q) (v : ι → ℝ) (s : D.Time)

def priceRate (x : ℝ) :=
  A.adjustedRate (D.temp 2 s,v,x) B s (D.a (s,x)) (D.ρ (s,x)) (Score.J (D.data A.P) q (s,x))

def meanRate (m : ℕ) :=
  (m : ℝ)*s.val^(m-1)*A.E (Q s) (D.temp m s) v +
    ∫ x, A.net D m (s,v,x) ∂(Q s : Measure ℝ)

theorem rate_eq (hp : B.Polynomial) (x : ℝ) :
    A.priceRate D B q v s x = 2*s.val*A.entropy (D.temp 2 s,v,x) +
      A.net D 2 (s,v,x) - s.val^2/2 *
      Score.change (A.current (D.temp 2 s) v) (D.a (s,x)) (Score.J (D.data A.P) q (s,x)) x := by
  rw [(A.production_eq D 2 B (s,v,x)).2,A.production_split D 2 B (s,v,x) hp]
  dsimp only [priceRate,adjustedRate,adjusted,mixedCoefficient,point,Market.temp]
  ring

theorem priceRate_integral (hp : B.Polynomial) (hs : Score.Good (D.data A.P) q s) :
    Integrable (A.priceRate D B q v s) (Q s : Measure ℝ) ∧
    (∫ x, A.priceRate D B q v s x ∂(Q s : Measure ℝ)) = A.meanRate D (Q := Q) v s 2 := by
  obtain ⟨hi,he⟩ := Score.parts q hs.1 hs.2
    (A.current_smooth (D.temp 2 s) v) (A.current_compact (D.temp 2 s) v)
  have he' := (A.total_entropy_integrable (Q s) (D.temp 2 s) v).const_mul (2*s.val)
  have hn := (A.average_net D 2 (Q s) s v).1
  rw [funext (A.rate_eq D B q v s hp)]
  refine ⟨(he'.add hn).sub (hi.const_mul (s.val^2/2)),?_⟩
  erw [integral_sub (he'.fun_add hn) (hi.const_mul (s.val^2/2)),integral_add he' hn,
    integral_const_mul,integral_const_mul,he,mul_zero,sub_zero]
  norm_num [meanRate,E]

end Stage

end
end LSV.Calibration.CIR
