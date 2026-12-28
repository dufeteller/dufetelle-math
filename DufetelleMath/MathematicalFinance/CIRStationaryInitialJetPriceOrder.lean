/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetSystem

/-! Correlation budgets and the physical stationary system of §19.1 in manuscript order. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Corr" => C(I,BoundedContinuousFunction ℝ ℝ)

/-- The low-order scalar budget only samples the correlation and its first price derivative. -/
noncomputable def cirStationaryInitialFirstPriceBudget (ρ : Corr) : ℝ :=
  max 0 (sSup (Set.range fun p : I × ℝ => |ρ p.1 p.2| + |deriv (ρ p.1) p.2|))

theorem cirStationaryInitialFirstPriceBudget_nonneg (ρ : Corr) :
    0 ≤ cirStationaryInitialFirstPriceBudget ρ := le_max_left _ _

/-- A uniform derivative bound makes the intrinsic first-order budget a genuine majorant. -/
theorem cirStationaryInitialPrice_add_deriv_le_firstPriceBudget (ρ : Corr) {M : ℝ}
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρx : ∀ t x, |deriv (ρ t) x| ≤ M) (t : I) (x : ℝ) :
    |ρ t x| + |deriv (ρ t) x| ≤ cirStationaryInitialFirstPriceBudget ρ := by
  let f (p : I × ℝ) := |ρ p.1 p.2| + |deriv (ρ p.1) p.2|
  have h : BddAbove (Set.range f) := by
    refine ⟨r+M,?_⟩
    rintro y ⟨p,rfl⟩
    exact add_le_add (hρb p.1 p.2) (hρx p.1 p.2)
  exact (le_csSup h (Set.mem_range_self (f := f) (t,x))).trans (le_max_right _ _)

/-- The stationary cutoff is positive and depends on no choice of price jet order. -/
noncomputable def cirStationaryInitialVarianceCap (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate)
    (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ρ : Corr) : ℝ :=
  cirStationaryInitialHigherPhysicalInverseCap hb.le hν hr hξ hr₀ hr₁
    (cirStationaryInitialFirstPriceBudget_nonneg ρ)

theorem cirStationaryInitialVarianceCap_pos (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate)
    (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ρ : Corr) :
    0 < cirStationaryInitialVarianceCap hb hν hr hξ hr₀ hr₁ ρ :=
  cirStationaryInitialHigherPhysicalInverseCap_pos hb.le hν hr hξ hr₀ hr₁
    (cirStationaryInitialFirstPriceBudget_nonneg ρ)

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

/-- With s ≥ 4, the system controls the light order s and heavy order s−1.
Existence and boundedness of the first s+3 price derivatives suffice. -/
theorem cirStationaryInitialJetSystem_of_priceDerivatives (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (ρ : Corr) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryInitialVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t : ℝ → ℝ)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t : ℝ → ℝ) x‖ ≤ M) :
    CIRPhysicalJetSystem hν hr T₀ (s-1) (cirStationaryInitialJetFamily ha hb.le hν hr ξ ρ) := by
  have hρx (t : I) (x : ℝ) : |deriv (ρ t) x| ≤ M := by
    simpa only [iteratedDeriv_one,Real.norm_eq_abs] using hρB 1 (by omega) t x
  have hρd := cirStationaryInitialPrice_add_deriv_le_firstPriceBudget ρ hρb hρx
  have htop : s-1+3 < s+3 := by omega
  refine cirStationaryInitialJetSystem ha hb.le hν hr hξ hr₀ hr₁
    (cirStationaryInitialFirstPriceBudget_nonneg ρ) ha₀.le ρ hρb hρd (s-1) hM ?_ ?_
  · intro t
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩
    · exact fun k hk => (hρ k (hk.trans_lt htop) t).continuous
    · exact fun k hk => hρ k (hk.trans htop) t
  · exact fun k hk => hρB k (hk.trans htop.le)

end DufetelleMath.MathematicalFinance
