/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rank-one correction at the critical logarithmic contrast
-/

open MeasureTheory Real Set

set_option autoImplicit false

namespace LSV.Calibration.Comparison.LevelCorrection

/-- A common small perturbation lifts every zero of a nonnegative form
on a compact parameter space. -/
theorem lift_zeros {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (q g : X → ℝ) (hq : Continuous q) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ q x) (hz : ∀ x, q x = 0 → 0 < g x)
    {cap : ℝ} (hc : 0 < cap) :
    ∃ e δ : ℝ, 0 < e ∧ e < cap ∧ 0 < δ ∧ ∀ x, δ ≤ q x + e * g x := by
  suffices ∃ e : ℝ, 0 < e ∧ e < cap ∧ ∀ x, 0 < q x + e * g x by
    obtain ⟨e, he, hu, hp⟩ := this
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hq.add (continuous_const.mul hg) : Continuous (fun x => q x + e * g x)).continuousOn
    exact ⟨e, _, he, hu, hp x, fun y => hx (mem_univ y)⟩
  let S := {x | g x ≤ 0}
  by_cases hs : S.Nonempty
  · have hS : IsCompact S := (isClosed_le hg continuous_const).isCompact
    obtain ⟨a, ha, hqa⟩ := hS.exists_isMinOn hs hq.continuousOn
    obtain ⟨b, hb, hgb⟩ := hS.exists_isMinOn hs hg.continuousOn
    have hu : 0 < q a := (hn a).lt_of_ne (fun h => (hz a h.symm).not_ge ha)
    have hv : g b ≤ 0 := hb
    obtain ⟨e, he, he'⟩ := exists_between (show 0 < min cap (q a / (1 - g b)) from
      lt_min hc (div_pos hu (by linarith)))
    obtain ⟨hec, hd⟩ := lt_min_iff.mp he'
    refine ⟨e, he, hec, fun x => ?_⟩
    by_cases hx : x ∈ S
    · have h1 : q a ≤ q x := hqa hx
      have h2 : g b ≤ g x := hgb hx
      nlinarith [(lt_div_iff₀ (by linarith : 0 < 1 - g b)).mp hd]
    · have hp : 0 < g x := lt_of_not_ge hx
      exact add_pos_of_nonneg_of_pos (hn x) (mul_pos he hp)
  · refine ⟨cap / 2, by linarith, by linarith, fun x => ?_⟩
    have hp : 0 < g x := lt_of_not_ge (fun h => hs ⟨x,h⟩)
    exact add_pos_of_nonneg_of_pos (hn x) (mul_pos (half_pos hc) hp)

/-- The two log moments for the mode with zero trace at the lower end. -/
theorem lower_moments (s : ℝ) :
    (∫ x in (0 : ℝ)..π, exp (s * x / 2) * (s * cos (x / 2) - sin (x / 2))) = -2 := by
  let F := fun x : ℝ => 2 * exp (s * x / 2) * cos (x / 2)
  have he : F π - F 0 = -2 := by simp [F]
  rw [← he]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · intro x _
    have hd := (hasDerivAt_id' x).div_const 2
    have hu := (((hasDerivAt_id' x).const_mul s).div_const 2).exp
    convert (hu.const_mul 2).mul hd.cos using 1
    all_goals first | rfl | ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The two log moments for the mode with zero trace at the upper end. -/
theorem upper_moments (s : ℝ) :
    (∫ x in (0 : ℝ)..π, exp (s * x / 2) * (cos (x / 2) + s * sin (x / 2))) =
      2 * exp (s * π / 2) := by
  let F := fun x : ℝ => 2 * exp (s * x / 2) * sin (x / 2)
  have he : F π - F 0 = 2 * exp (s * π / 2) := by simp [F]
  rw [← he]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · intro x _
    have hd := (hasDerivAt_id' x).div_const 2
    have hu := (((hasDerivAt_id' x).const_mul s).div_const 2).exp
    convert (hu.const_mul 2).mul hd.sin using 1
    all_goals first | rfl | ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Scaled two-moment determinant after inserting the product of the
diagonal entries of the Gram matrix. -/
theorem scaled_determinant (C z t u : ℝ) :
    (z + t + u)^2 - (C * t * u + (t + u)^2) =
      z^2 + 2 * z * (t + u) - C * t * u := by
  ring

/-- Eliminate both tangent poles using the sine and cosine addition laws. -/
theorem pole_removal (C z c d s t : ℝ) :
    z^2 * (c * d) + 2 * z * (s * d + c * t) - C * s * t =
    z^2 * (c * d - s * t) + 2 * z * (s * d + c * t) +
      (z^2 - C) * (s * t) := by
  ring

/-- Positive determinant for the remaining half-lengths through log 42.
The variables x,y are cosine and sine of the half-length and p is
the product of the half-piece sines. -/
theorem determinant_past_half_pi {C x y p : ℝ} (hu : C ≤ 41^2 / 42)
    (hx : -(3 / 10 : ℝ) ≤ x) (hy : (191 / 200 : ℝ) ≤ y) (hp : 0 ≤ p) :
    0 < (127 / 20)^2 * x + 2 * (127 / 20) * y + ((127 / 20)^2 - C) * p := by
  have h := mul_nonneg (by linarith : 0 ≤ (127 / 20)^2 - C) hp
  linarith

end LSV.Calibration.Comparison.LevelCorrection
