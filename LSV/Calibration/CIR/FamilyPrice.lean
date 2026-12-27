/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceFloor

/-!
# Two-sided strip bounds for regularized prices independent of the target index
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

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}


abbrev Q (n : ℕ) := (F.U n).F.Z.Q
abbrev q (n : ℕ) : PriceDensity D.T (F.Q n) := (F.U n).F.q
abbrev ν (n : ℕ) := (F.U n).h.ν
abbrev density (n : ℕ) := (F.U n).h.p

theorem equation (n : ℕ) : V5.PriceEquation (F.a n) D.T (F.Q n) := (F.U n).F.equation

theorem continuous (n : ℕ) : ContinuousOn (F.q n).q (Ioc 0 D.T ×ˢ univ) :=
  ((D.withTarget (F.target n)).target P).joint (F.equation n) (F.q n)

theorem strips (hδ : 0 < δ) (R : ℝ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n t, t ∈ Icc δ D.T → ∀ x, |x| ≤ R →
      (F.q n).q (t,x) ∈ Icc b B := by
  obtain ⟨c,C,hc,hC,h⟩ := D.H.uniform_transitions D.pos
  have hh := floor_integral hc hC D.pos hδ R (μ.map Prod.fst)
  refine ⟨_,C/√δ,hh.2,by positivity,?_⟩
  intro n t ht x hx
  have hu := h (F.target n) (F.same n)
  have he := lower (F.target n) (F.q n) (F.equation n) hu hδ ht hx
  rw [show F.Q n 0 = μ.map Prod.fst from F.same_law n] at he
  exact ⟨he,(upper (F.target n) (F.q n) (F.equation n) hu
    ⟨hδ.trans_le ht.1,ht.2⟩ x).trans
    (div_le_div_of_nonneg_left hC.le (by positivity) (sqrt_le_sqrt ht.1))⟩

theorem projected (n : ℕ) (ht : t ∈ Icc 0 D.T) :
    (F.ν n t).map Prod.fst = F.Q n t := (F.U n).h.price t ht

theorem joint_start (n : ℕ) : F.ν n 0 = μ := (F.U n).h.start

theorem joint_continuous (n : ℕ) : ContinuousOn (F.ν n) (Icc 0 D.T) := (F.U n).h.continuous

theorem joint_lives (n : ℕ) (t : ℝ) :
    ∀ᵐ z ∂(F.ν n t : Measure (ℝ × ℝ)), 0 ≤ z.2 := (F.U n).h.lives t

end Family

end Regularization

end
end LSV.Calibration.CIR
