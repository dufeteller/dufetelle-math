/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PointwisePriceProfileApproximation
import DufetelleMath.MathematicalFinance.CIRStationaryInitialBandEquivalences

/-! A common order-independent stationary variance threshold for pointwise time profiles. -/

open Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Corr" => C(I,BoundedContinuousFunction ℝ ℝ)

/-- The low-order scalar budget only samples the correlation and its first price derivative. -/
noncomputable def cirStationaryPointwiseFirstPriceBudget (ρ : I → ℝ → ℝ) : ℝ :=
  max 0 (sSup (Set.range fun p : I × ℝ => |ρ p.1 p.2| + |deriv (ρ p.1) p.2|))

theorem cirStationaryPointwiseFirstPriceBudget_nonneg (ρ : I → ℝ → ℝ) :
    0 ≤ cirStationaryPointwiseFirstPriceBudget ρ := le_max_left _ _

/-- A uniform derivative bound makes the intrinsic first-order budget a genuine majorant. -/
theorem cirStationaryPointwisePrice_add_deriv_le_firstPriceBudget (ρ : I → ℝ → ℝ) {M : ℝ}
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρx : ∀ t x, |deriv (ρ t) x| ≤ M) (t : I) (x : ℝ) :
    |ρ t x| + |deriv (ρ t) x| ≤ cirStationaryPointwiseFirstPriceBudget ρ := by
  let f (p : I × ℝ) := |ρ p.1 p.2| + |deriv (ρ p.1) p.2|
  have h : BddAbove (Set.range f) := by
    refine ⟨r+M,?_⟩
    rintro y ⟨p,rfl⟩
    exact add_le_add (hρb p.1 p.2) (hρx p.1 p.2)
  exact (le_csSup h (Set.mem_range_self (f := f) (t,x))).trans (le_max_right _ _)

/-- The stationary cutoff is positive and depends on no choice of price jet order. -/
noncomputable def cirStationaryPointwiseVarianceCap (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate)
    (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ρ : I → ℝ → ℝ) : ℝ :=
  cirStationaryInitialHigherPhysicalInverseCap hb.le hν hr hξ hr₀ hr₁
    (cirStationaryPointwiseFirstPriceBudget_nonneg ρ)

theorem cirStationaryPointwiseVarianceCap_pos (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate)
    (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ρ : I → ℝ → ℝ) :
    0 < cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ :=
  cirStationaryInitialHigherPhysicalInverseCap_pos hb.le hν hr hξ hr₀ hr₁
    (cirStationaryPointwiseFirstPriceBudget_nonneg ρ)

/-- Supremum-norm continuous approximations for §19.1 with the common first-order budget
of the original profile. They satisfy the estimates for light order s and heavy order s−1. -/
theorem exists_cirStationaryPointwiseApproximants (ρ : I → ℝ → ℝ)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    ∃ c : ℕ → Corr,
      (∀ t x, Tendsto (fun m => c m t x) atTop (𝓝 (ρ t x))) ∧
      (∀ i t x, |c i t x| ≤ r) ∧
      (∀ i t x, |c i t x| + |deriv (c i t) x| ≤ cirStationaryPointwiseFirstPriceBudget ρ) ∧
      (∀ i t, ContDiff ℝ (s-1+3 : ℕ) (c i t : ℝ → ℝ)) ∧
      (∀ i k, k ≤ s-1+3 → ∀ t x, ‖iteratedDeriv k (c i t : ℝ → ℝ) x‖ ≤ M) := by
  have hρx (t : I) (x : ℝ) : |deriv (ρ t) x| ≤ M := by
    simpa only [iteratedDeriv_one,Real.norm_eq_abs] using hρB 1 (by omega) t x
  have hρd := cirStationaryPointwisePrice_add_deriv_le_firstPriceBudget ρ hρb hρx
  obtain ⟨c,hc,hcb,hcd,_,hcB,hcD,_⟩ :=
    exists_pointwiseCorrelationApproximation ρ s hM ht hρb hρd hρ hρB
  refine ⟨c,hc,hcb,hcd,?_,fun i k hk => hcB i k (by omega)⟩
  rw [show s-1+3 = s+2 by omega]
  exact hcD

end DufetelleMath.MathematicalFinance
