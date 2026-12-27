/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DirectBudget
import LSV.Calibration.CIR.LinearFamily

/-!
# Corollary 2. Strong calibration from a single positive moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model point measurable_point)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}


namespace Extension
variable {K : ℝ≥0} {φ : ℕ → smoothCompactTests}


variable {b : ℝ}

theorem first_of_power (hb : 1 < b)
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    Integrable Prod.snd (μ : Measure (ℝ × ℝ)) := by
  refine ((integrable_const (1:ℝ)).fun_add hi).mono' measurable_snd.aestronglyMeasurable ?_
  filter_upwards [hy] with z hz
  rw [Real.norm_of_nonneg hz]
  rcases le_total z.2 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (rpow_nonneg hz _))
  exact ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le h hb.le)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem signed_absorption {x N B ε : ℝ} (hn : 0 < N) (he : 0 < ε)
    (h : (2*x)^2 ≤ B*N) : x ≤ ε*N+|B|/ε := by
  apply le_of_sq_le_sq _ (by positivity)
  have hu := h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn.le)
  have hi : ε*N*(|B|/ε) = |B| * N := by field_simp
  nlinarith only [hu,hi,sq_nonneg x,sq_nonneg (ε*N-|B|/ε)]

/-- Direct moment criterion (8). No inverse moment of the initial law is used. -/
theorem corollary_two.{u} (D : Market) (P : Parameters) (hr : D.Spatial K)
    (hν : 1 < P.ν) (hb : 1 < b) (he : 1/b+1/P.ν < 1)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    StrongCalibration.{u} D P μ := by
  obtain ⟨p,m,hp,hp',hm,hm',he'⟩ := Direct.exponents hν hb he
  have hh := first_of_power hb hy hi
  obtain ⟨S,B,_,J,hJ,F,_,hF⟩ := Regularization.select_linear P D hr hm hx hy hh
  obtain ⟨C,hC⟩ := Quadratic.Construction.estimate_eighty_two P D hr hb hp hp' hm' he' hx hy hi
  apply F.strong hr hx hh hm' (hν.le.trans hm')
  apply F.absorb hJ hF
  intro ε hε
  refine ⟨|C|/ε,fun n => ?_⟩
  obtain ⟨hd,hb'⟩ := hC (F.target n) (F.same n) (F.U n)
  exact signed_absorption (zero_lt_one.trans_le (F.U n).one_le) hε ((F.U n).signed_square hd hb')
end Extension
end
end LSV.Calibration.CIR
