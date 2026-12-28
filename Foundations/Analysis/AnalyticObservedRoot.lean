/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DenseBilinearExtension
import Foundations.Analysis.AnalyticSquareIncrement
import Mathlib.Analysis.Real.Sqrt

/-! A positive square-root increment in a dense normed subspace. -/

open Filter
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {D E I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem positiveRoot {a b : ℝ} (hb : ‖b‖ < 1) (h : 2 * b + b * b = a) :
    1 + b = Real.sqrt (1 + a) := by
  have hp := (abs_lt.mp (show |b| < 1 from hb)).1
  have he : 1 + a = (1 + b)^2 := by rw [← h]; ring
  rw [he, Real.sqrt_sq (show 0 ≤ 1 + b by linarith)]

/-- Solve the quadratic equation in the completion and recover the analytic
series in the original norm. The range criterion only concerns smoothness
of the positive root in applications to spaces of finite jets. -/
theorem exists_analyticObservedRoot
    (L : D →ₗᵢ[ℝ] E) (hd : DenseRange L) (M : D →L[ℝ] D →L[ℝ] D)
    (P : I → E →L[ℝ] ℝ) (hb : ∀ i u, ‖P i u‖ ≤ ‖u‖)
    (hp : ∀ i x y, P i (L (M x y)) = P i (L x) * P i (L y))
    (hrange : ∀ x : D, ‖x‖ < 1 → ∀ u : E,
      (∀ i, 1 + P i u = Real.sqrt (1 + P i (L x))) → ∃ y, L y = u) :
    ∃ f : D → D, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : D), ∀ i, 1 + P i (L (f x)) = Real.sqrt (1 + P i (L x)) := by
  obtain ⟨N,hN⟩ := exists_denseBilinearExtension L hd M
  have hP (i : I) := denseBilinearExtension_observation L hd M N hN (P i) (hp i)
  obtain ⟨r,ha,h₀,he⟩ := exists_analyticSquareIncrement N
  let g : D → E := r ∘ L
  have hg : ContinuousAt g 0 :=
    (show ContinuousAt r (L 0) by rw [map_zero]; exact ha.continuousAt).comp L.continuous.continuousAt
  have hz : g 0 = 0 := by simp [g,h₀]
  have hq : ∀ᶠ x in 𝓝 (0 : D), (2:ℝ) • g x + N (g x) (g x) = L x :=
    (show Tendsto L (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using L.continuous.continuousAt (x := 0) |>.tendsto).eventually he
  have hs : ∀ᶠ x in 𝓝 (0 : D), ∀ i, 1 + P i (g x) = Real.sqrt (1 + P i (L x)) := by
    have hu : ∀ᶠ x in 𝓝 (0 : D), ‖g x‖ < 1 :=
      hg.norm.eventually (gt_mem_nhds (by simp [hz]))
    filter_upwards [hq,hu] with x hx h1 i
    apply positiveRoot ((hb i _).trans_lt h1)
    have h := congrArg (P i) hx
    rwa [map_add,map_smul,smul_eq_mul,hP i] at h
  classical
  let f (x : D) : D := if h : ∃ y, L y = g x then h.choose else 0
  have hl : g =ᶠ[𝓝 0] L ∘ f := by
    have hu : ∀ᶠ x in 𝓝 (0 : D), ‖x‖ < 1 :=
      (continuousAt_id (x := (0 : D))).norm.eventually (gt_mem_nhds (by simp))
    filter_upwards [hs,hu] with x hx h1
    have h := hrange x h1 _ hx
    change g x = L (f x)
    rw [show f x = h.choose by exact dite_eq_left h]
    exact h.choose_spec.symm
  refine ⟨f,analyticAt_squareIncrement_of_isometry M N L (fun x y => (hN x y).symm)
    f g hg hz hl hq,L.injective ?_,?_⟩
  · exact hl.eq_of_nhds.symm.trans (hz.trans (map_zero L).symm)
  · filter_upwards [hl,hs] with x hx hx' i
    exact (congrArg (fun u => 1 + P i u) hx.symm).trans (hx' i)

end DufetelleMath.Analysis
