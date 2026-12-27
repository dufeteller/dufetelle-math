/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DirectExponents
import LSV.Calibration.CIR.UniformCost

/-!
# The direct criterion controls both the signed pairing and its regularizations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


variable {b H L : ℝ} {k : ℝ≥0}

theorem premium_budget (hb : 0 < b) (hp : 0 < p) (hm : 0 < (m:ℝ))
    (he : 1/b+1/p+1/(m:ℝ) ≤ 1) (h₁ : Budget U.law (fun z => U.M z ^ b) H)
    (h₂ : Budget U.law (fun z => U.reverse z ^ p) L)
    (h₃ : Budget U.law (U.toll (2*m)) K) :
    Budget U.law U.premium (8*(H+L+K)) := by
  obtain ⟨hi,hu⟩ := (((h₁.add h₂).add h₃).scale (by norm_num : (0:ℝ) ≤ 8)).dominate
    U.premium_meas.aestronglyMeasurable (by
      filter_upwards [U.ae_fibres] with z hz
      have hh := U.reverse_pos hz
      have hf : 0 < U.M z := Physical.mean_pos _ _
      have ht := (U.toll_bounds (2*m) z).1
      have hx := rpow_nonneg hf.le b
      have hy := rpow_nonneg hh p
      rw [premium,abs_of_nonneg (by positivity)]
      refine Direct.three hf.le hh (sq_nonneg _) hb hp hm he
        (by linarith) (by linarith) (by linarith) ?_
      rw [rpow_natCast,← sq_abs,← pow_mul]
      unfold toll
      linarith [pow_nonneg (abs_nonneg (U.F.q.score z)) (2*m)])
  exact ⟨hi,(le_abs_self _).trans hu⟩

/-- Uniform in the smooth target. This controls (82) with additional terms
for the logarithm and the derivative before multiplication by the flux. -/
theorem estimate_eighty_two (P : Parameters) (D : Market) (hr : D.Spatial k)
    (hb : 1 < b) (hp : 1 < p) (hp' : p < P.ν) (hm : P.ν ≤ m)
    (he : 1/b+1/p+1/(m:ℝ) ≤ 1)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {reg : Regime} (V : Construction (D.withTarget A) P μ m reg),
        (∀ᵐ z ∂V.law, V.Reverse z) ∧ Budget V.law V.premium B := by
  obtain ⟨H,hH⟩ := uniform_positive P D m hr hb hx hy hi
  obtain ⟨K,_,hK⟩ := uniform_toll (m := m) (N := 2*m) D P (by push_cast;linarith)
    (by push_cast;linarith)
  refine ⟨8*(H+D.T*mellinCost P D.T p m+K),?_⟩
  intro a A ha reg V
  obtain ⟨hi',hu⟩ := V.conditional_inverse hp.le hp' hm
  exact ⟨hi',V.premium_budget (zero_lt_one.trans hb) (zero_lt_one.trans hp)
    (P.positive.trans_le hm) he (hH A V) hu (hK A ha V)⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
