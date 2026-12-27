/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TensorLimits

/-!
# The joint equation tested against a compact price test and a CIR layer
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (Point Cylinder Model testDx testDy testDx_spec testDy_spec)
open SmoothCut (θ C)
namespace Tensor
variable {D : Market} {P : Parameters} {n : ℕ} {u v : ℝ → ℝ} {ν y : ℝ}

open LSV.Interval (Balance DominatedLimit ColumnLimit)
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → smoothCompactTests}
  {F : Sequence D P μ φ} (L : F.Limit)


open LSV.Interval (sliceAverage)

def observable (u : ℝ → ℝ) (ν : ℝ) (n : ℕ) (w : Point) := u w.2.1*lift ν n w.2.2

theorem balance (hφ : V5.Tests.Core φ) (hu : Regular u) (n : ℕ) :
    Balance (D.model P) μ L.ν ((D.model P).occupation L.p)
      (observable u P.ν n) (generator D P L.p u (lift P.ν n)) := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := LSV.Interval.Exhaustion.exists_columns
  obtain ⟨h₁,h₂,h₃⟩ := bounds P.positive n
  have hs := smooth P.ν n
  have hi (η : ProbabilityMeasure (ℝ × ℝ)) (hη : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), 0 ≤ z.2) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun k z => probe hu.1 hs (G k) z)
        (fun z => u z.1*lift P.ν n z.2) := by
    obtain ⟨A,hA⟩ := hu.bound
    have hh : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖u z.1*lift P.ν n z.2‖ ≤ A*C P.ν := by
      filter_upwards [hη] with z hz
      rw [norm_mul]
      exact mul_le_mul (hA _) (lift_bound P.positive n hz) (norm_nonneg _)
        ((norm_nonneg _).trans (hA z.1))
    simpa only [mul_one,id_eq] using! (hg.base id).weight hh
  have hb (g : smoothCompactTests) : Balance (D.model P) μ L.ν ((D.model P).occupation L.p)
      (fun w => g w.2) (Physical.action D P L.p g) := by
    refine ⟨LSV.Interval.compact_lift g measurable_id,
      fun _ _ => LSV.Interval.compact_lift g measurable_id,L.action_integrable g,fun t ht => ?_⟩
    exact sub_eq_iff_eq_add'.mpr (L.balance hφ g ht)
  refine Balance.limit (fun k => hb (probe hu.1 hs (G k))) (hi μ ?_) (fun t _ => hi _ (L.lives t))
    (columns L hu hs h₁ h₂ h₃ hg hx hy hxx hxy hyy)
  rw [← L.start]
  exact L.lives _

theorem generator_meas (hu : Regular u) (hv : ContDiff ℝ ∞ v) :
    Measurable (generator D P L.p u v) := by
  have hm := (Physical.variance_measurable D L.measurable).comp
    LSV.Interval.measurable_cylinderPoint
  have hx := hu.1.continuous.measurable
  have hy := hv.continuous.measurable
  have hh := (D.data P).mb
  have he := (D.data P).meta'
  have hc : Measurable (Physical.covariance D P L.p) :=
    ((D.data P).mrho.mul he).mul hm.sqrt
  have hp : Measurable (Physical.price D L.p) := hm
  unfold generator
  fun_prop

theorem temporal (hφ : V5.Tests.Core φ) (hu : Regular u) (n : ℕ) :
    let a := generator D P L.p u (lift P.ν n)
    let f := sliceAverage L.ν (observable u P.ν n)
    AbsolutelyContinuousOnInterval f 0 D.T ∧
    ∀ᵐ t ∂(D.model P).clock, Integrable (fun z => a (t,z)) (L.ν t : Measure (ℝ × ℝ)) ∧
      HasDerivAt f (sliceAverage L.ν a t) t := by
  have h := balance L hφ hu n
  obtain ⟨hg,hi,hb⟩ := (D.model P).disintegrate L.measurable L.nonnegative L.slices
    (generator_meas L hu (smooth P.ν n)) h.rate
  have ht := LSV.Interval.integral_balance_regular (F := sliceAverage L.ν (observable u P.ν n))
    D.pos.le hi (fun t h' => by
      rw [hb t h',← h.identity t h']
      unfold sliceAverage
      rw [L.start])
  exact ⟨ht.1,hg.and ht.2⟩

end Tensor

end
end LSV.Calibration.CIR
