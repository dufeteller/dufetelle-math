/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassAbsorption
import LSV.Calibration.CIR.LinearFamily

/-!
# Uniform energy from a positive initial moment alone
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


open Truncated (Orders)
variable {b : ℝ}

theorem select_quadratic (P : Parameters) (D : Market) (hr : D.Spatial k) (hm : 2 ≤ m)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, 0 < B ∧ ∃ J > (0:ℝ),
      ∃ F : Family D P μ m,
        (∀ n, F.a n = average D.a (Flux.radius n)) ∧
        ∀ n, (F.U n).N ≤ B + J*(F.U n).signed := by
  obtain ⟨B,hB,J,hJ,hv⟩ := Quadratic.uniform P D hr hm hx hy hi
  let A (n : ℕ) := elliptic D.H (Flux.radius_pos n)
  have he (n : ℕ) := same D.H (Flux.radius_pos n)
  have hs (n : ℕ) := second D.H (Flux.radius_pos n)
  choose U hU using fun n => hv (A n) (he n) (hs n)
  exact ⟨B,hB,J,hJ,⟨_,A,he,hs,fun n _ => error D.H (Flux.radius_pos n),U⟩,fun _ => rfl,hU⟩

namespace Family
variable (F : Family D P μ m) (R : Orders P.ν b)

/-- Uniform absorption in (77) at any precision, before taking the limit in
the smoothing index. The moment order is independent of the target. -/
theorem estimate_seventy_seven (hr : D.Spatial k)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ)))
    (hm : P.ν ≤ m) (hk : 2*(R.k:ℝ) ≤ m) :
    ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ n, |(F.U n).signed| ≤ ε*(F.U n).N+C := by
  obtain ⟨γ,δ,hd,hγ,hδ⟩ := R.balance
  obtain ⟨H,hH⟩ := Construction.uniform_supply P D m hr (by linarith [R.high] : 1 < b) hx hy hi
  obtain ⟨B,_,hB⟩ := Construction.uniform_toll D P (N := R.k) (m := m)
    (by linarith [R.large]) (by linarith [R.large])
  obtain ⟨J,_,hJ⟩ := Construction.mass_resolutions R D hd.le hk
  intro ε hε
  obtain ⟨c,hc,C,hC⟩ := Construction.signedCost_small R D.H.hi D.T m B H J γ δ hε
  refine ⟨C,fun n => ?_⟩
  have he := (F.U n).signed_truncated R hm (hH (F.target n) (F.U n))
    (hB (F.target n) (F.same n) (F.U n)) (hJ J le_rfl (F.target n) (F.same n) (F.U n))
    hγ hδ hc
  change _ ≤ Construction.signedCost R (F.target n).hi D.T m B H J γ δ c (F.U n).N at he
  rw [(F.same n).2.1] at he
  exact he.trans (hC _ (F.U n).one_le)

end Family

end Regularization

end
end LSV.Calibration.CIR
