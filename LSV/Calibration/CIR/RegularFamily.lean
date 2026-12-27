/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorEnergy
import LSV.Calibration.CIR.PriceRegularization

/-!
# Calibrated solutions along approximations of a spatially Lipschitz target
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}


/-- The convergence is uniform in price for all dates. No time modulus is required. -/
structure Family (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℕ)
    (reg : Regime := .quadratic) where
  a : ℕ → Field
  target : ∀ n, V5.Elliptic (a n) D.T
  same : ∀ n, D.H.SameBounds (target n)
  second : ∀ n, Fisher.SpatialSecond D.T (a n)
  error : ∀ n t, t ∈ Icc 0 D.T → ∀ x, |a n (t,x)-D.a (t,x)| ≤ D.H.K*Flux.radius n
  U : ∀ n, Construction (D.withTarget (target n)) P μ m reg

namespace Family
variable {reg : Regime} (F : Family D P μ m reg)

def Moment (p K : ℝ) := ∀ n, (F.U n).InverseMoment p K

def Bounded := ∃ C > (0:ℝ), ∀ n, (F.U n).N ≤ C

theorem limit {t : ℝ} (ht : t ∈ Icc 0 D.T) (x : ℝ) :
    Tendsto (fun n => F.a n (t,x)) atTop (𝓝 (D.a (t,x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => F.error n t ht x)
    (by simpa only [mul_zero] using Flux.radius_limit.const_mul (D.H.K:ℝ))

theorem same_law (n : ℕ) : (F.U n).F.Z.Q 0 = μ.map Prod.fst := (F.U n).F.Z.initial_price

end Family

theorem select (P : Parameters) (hp : 2 < p) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ (D : Market) {k : ℝ≥0}, D.Spatial k →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)},
      Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)) →
      (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2) →
      Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)) →
      ∀ m : ℕ, M ≤ m → ∃ F : Family D P μ m,
        (∀ n, F.a n = average D.a (Flux.radius n)) ∧
        ∀ K, F.Moment p K → F.Bounded := by
  obtain ⟨M,hM,h⟩ := Construction.energy_under_M P hp
  refine ⟨M,hM,?_⟩
  intro D k hr μ hx hy hi m hm
  obtain ⟨B,hB,J,hJ,hv,hu⟩ := h D hr hx hy hi m hm
  let A (n : ℕ) := elliptic D.H (Flux.radius_pos n)
  have he (n : ℕ) := same D.H (Flux.radius_pos n)
  have hs (n : ℕ) := second D.H (Flux.radius_pos n)
  choose U hU using fun n => hv (A n) (he n) (hs n)
  let F : Family D P μ m := ⟨_,A,he,hs,fun n _ => error D.H (Flux.radius_pos n),U⟩
  refine ⟨F,fun _ => rfl,?_⟩
  intro K hK
  obtain ⟨C,hC⟩ := hu K
  exact ⟨max 1 C,lt_max_of_lt_left one_pos,fun n =>
    (hC (A n) (he n) (U n) (hU n) (hK n)).trans (le_max_right ..)⟩

end Regularization

end
end LSV.Calibration.CIR
