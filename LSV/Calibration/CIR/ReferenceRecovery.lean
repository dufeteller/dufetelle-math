/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceDistribution

/-!
# Undoing the time and density weights in the weak limit
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}


def recover (q : PriceDensity T Q) (b G : Field) (z : ℝ × ℝ) :=
  G z*√(exactDensity q b z)/(z.1*q.q z)

theorem recovered_budget (h : Multiplier T b) {G : Field} (hg : MemLp G 2 (plane T)) :
    Integrable (fun z => q.q z * (z.1^2 * recover q b G z^2)) (plane T) := by
  refine (bounded_product h.bound hg.integrable_sq).congr ?_
  filter_upwards [dates T,exact_positive q h] with z hz hp
  have ht := hz.1
  have hq : 0 < q.q z := q.positive _ hz _
  rw [recover,div_pow,mul_pow,Real.sq_sqrt hp,exactDensity]
  field_simp

theorem recovered_pair (φ : scalarCompactTests) (θ : ℝ → ℝ) (G : Field) :
    (fun z => G z * (√(exactDensity q b z)*tensor φ (divide θ) z)) =ᵐ[plane T]
      fun z => q.q z * (recover q b G z*tensor φ θ z) := by
  filter_upwards [dates T] with z hz
  have ht := hz.1
  have hq : 0 < q.q z := q.positive _ hz _
  rw [recover,← tensor_time (θ := θ) φ hz]
  field_simp

theorem scaled_pair (φ : scalarCompactTests) (θ : ℝ → ℝ) {p : Field}
    (hp : ∀ z, 0 ≤ p z) (R : Field) (he : 0 < ε) :
    (fun z => scaled p R ε z * (√(p z+ε)*tensor φ (divide θ) z)) =ᵐ[plane T]
      fun z => R z * tensor φ θ z := by
  filter_upwards [dates T] with z hz
  have hn := Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (hp z) he)
  rw [scaled,← tensor_time (θ := θ) φ hz]
  field_simp

end Fisher

end
end LSV.Calibration.CIR
