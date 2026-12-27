/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaEnergyCutoffs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Compact smooth realizations of positive-factor Lyapunov tests. -/

open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- On a compact positive factor interval, a smooth interior function agrees
with a compactly supported smooth test in a neighborhood of each point. -/
theorem exists_cirCompactFactorTest {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hNonneg : ∀ x > 0, 0 ≤ f x)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ x, 0 ≤ g x ∧ (0 < x → g x ≤ f x)) ∧
      ∀ x ∈ Icc l r, g =ᶠ[𝓝 x] f := by
  have hr := hl.trans_le hlr
  let ε := min (l/4) (1/(2*r))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hlo : 2*ε < l := by
    have h : ε ≤ l/4 := min_le_left _ _
    linarith
  have hhi : r < ε⁻¹ := by
    have h : ε ≤ (2*r)⁻¹ := (min_le_right (l/4) (1/(2*r))).trans_eq (one_div _)
    have he : 2*r ≤ ε⁻¹ := (le_inv_comm₀ (by positivity : 0 < 2*r) hε).2 h
    linarith
  let g (x : ℝ) := f x*cirCompactCutoff ε x
  have hc := cirCompactCutoff_smooth_support hε
  have hSupport : tsupport g ⊆ tsupport (cirCompactCutoff ε) := tsupport_mul_subset_right
  refine ⟨g, ?_, hc.2.1.of_isClosed_subset (isClosed_tsupport _) hSupport, hSupport.trans hc.2.2, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (cirCompactCutoff ε)
    · have hfx := (hf x (hc.2.2 hx)).contDiffAt (isOpen_Ioi.mem_nhds (hc.2.2 hx))
      exact hfx.mul hc.1.contDiffAt
    · have he : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (cirCompactCutoff ε)).isOpen_compl.mem_nhds hx] with y hy
        exact (congrArg (f y * ·) (image_eq_zero_of_notMem_tsupport hy)).trans (mul_zero _)
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x
    have hcRange := cirCompactCutoff_range ε x
    by_cases h : 0 < x
    · exact ⟨mul_nonneg (hNonneg x h) hcRange.1,
        fun _ => mul_le_of_le_one_right (hNonneg x h) hcRange.2⟩
    · have hZero : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h (hc.2.2 (hSupport hx)))
      exact ⟨hZero.ge,fun hx => (h hx).elim⟩
  · intro x hx
    have hInterior : x ∈ Ioo (2*ε) ε⁻¹ := ⟨hlo.trans_le hx.1,hx.2.trans_lt hhi⟩
    filter_upwards [isOpen_Ioo.mem_nhds hInterior] with y hy
    have hOne : cirCompactCutoff ε y = 1 := by
      simp only [cirCompactCutoff, cirLowerCutoff_eq_one hε hy.1.le,
        cirLowerCutoff_eq_zero (inv_pos.mpr hε) hy.2.le, sub_zero, mul_one]
    exact (congrArg (f y * ·) hOne).trans (mul_one _)

/-- The inverse power and its first two derivatives therefore have a compact
smooth realization on each positive compact localization interval. -/
theorem exists_cirCompactInversePowerTest (p : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, 0 ≤ g x ∧ (0 < x → g x ≤ x^(-p))) ∧
      ∀ x ∈ Icc l r, g x = x^(-p) ∧ deriv g x = deriv (fun y : ℝ => y^(-p)) x ∧
        deriv (deriv g) x = deriv (deriv (fun y : ℝ => y^(-p))) x := by
  have hf : ContDiffOn ℝ ∞ (fun x : ℝ => x^(-p)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun x hx => (show 0 < x from hx).ne'
  obtain ⟨g, hSmooth, hCompact, _, hBounds, hNear⟩ :=
    exists_cirCompactFactorTest hf (fun _ hx => Real.rpow_nonneg hx.le _) hl hlr
  exact ⟨g,hSmooth,hCompact,hBounds,fun x hx =>
    ⟨(hNear x hx).eq_of_nhds, (hNear x hx).deriv_eq, (hNear x hx).deriv.deriv_eq⟩⟩

end DufetelleMath.MathematicalFinance
