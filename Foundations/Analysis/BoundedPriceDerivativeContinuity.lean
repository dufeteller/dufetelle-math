/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Supremum norm continuity for derivative profiles on the full price line. -/

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.Analysis

/-- A common Lipschitz bound on the derivative upgrades continuity of the
original price profiles to continuity of their derivatives in the supremum norm. -/
theorem continuous_boundedPriceProfile_derivative {Θ : Type*} [TopologicalSpace Θ]
    (f f₁ : Θ → BoundedContinuousFunction ℝ ℝ) (hf : Continuous f)
    (hDeriv : ∀ t x, HasDerivAt (f t : ℝ → ℝ) (f₁ t x) x) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t x y, ‖f₁ t x-f₁ t y‖ ≤ L*|x-y|) : Continuous f₁ := by
  have hSlope (t : Θ) (x h : ℝ) (hh : 0 < h) :
      ‖f₁ t x-(f t (x+h)-f t x)/h‖ ≤ L*h := by
    obtain ⟨z,hz,hD⟩ := exists_deriv_eq_slope (f t : ℝ → ℝ) (show x < x+h by linarith)
      (f t).continuous.continuousOn (fun y _ => (hDeriv t y).differentiableAt.differentiableWithinAt)
    rw [(hDeriv t z).deriv,show x+h-x = h by ring] at hD
    rw [← hD]
    exact (hLip t x z).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonpos (sub_nonpos.mpr hz.1.le)]; linarith [hz.2]) hL)
  rw [continuous_iff_continuousAt]
  intro t₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let h := ε/(8*(L+1))
  have hh : 0 < h := by dsimp only [h]; positivity
  have hLh : L*h ≤ ε/8 := by
    dsimp only [h]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 8*(L+1))).2
    ring_nf
    linarith
  have hEvent := Metric.tendsto_nhds.mp (hf.continuousAt (x := t₀)) (ε*h/8) (by positivity)
  filter_upwards [hEvent] with t ht
  rw [dist_eq_norm] at ht ⊢
  have hValue (x : ℝ) : ‖f t x-f t₀ x‖ ≤ ‖f t-f t₀‖ := (f t-f t₀).norm_coe_le_norm x
  have hQ (x : ℝ) : ‖(f t (x+h)-f t x)/h-(f t₀ (x+h)-f t₀ x)/h‖ ≤ ε/4 := by
    rw [← sub_div, norm_div,Real.norm_of_nonneg hh.le]
    refine (div_le_iff₀ hh).2 ?_
    calc
      _ = ‖(f t (x+h)-f t₀ (x+h))-(f t x-f t₀ x)‖ := congrArg norm (by ring)
      _ ≤ ‖f t (x+h)-f t₀ (x+h)‖+‖f t x-f t₀ x‖ := norm_sub_le _ _
      _ ≤ ‖f t-f t₀‖+‖f t-f t₀‖ := add_le_add (hValue (x+h)) (hValue x)
      _ ≤ ε/4*h := by linarith only [ht]
  have hB : ‖f₁ t-f₁ t₀‖ ≤ ε/2 := by
    apply (BoundedContinuousFunction.norm_le (show 0 ≤ ε/2 by positivity)).mpr
    intro x
    let q := (f t (x+h)-f t x)/h
    let q₀ := (f t₀ (x+h)-f t₀ x)/h
    change ‖f₁ t x-f₁ t₀ x‖ ≤ ε/2
    calc
      _ ≤ ‖f₁ t x-q‖+‖q-f₁ t₀ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖f₁ t x-q‖+(‖q-q₀‖+‖q₀-f₁ t₀ x‖) := add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ L*h+(ε/4+L*h) := add_le_add (hSlope t x h hh)
        (add_le_add (hQ x) ((norm_sub_rev _ _).le.trans (hSlope t₀ x h hh)))
      _ ≤ ε/2 := by linarith
  exact hB.trans_lt (by linarith)

end DufetelleMath.Analysis
