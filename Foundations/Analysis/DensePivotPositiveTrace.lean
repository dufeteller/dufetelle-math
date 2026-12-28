/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.NegativePartEnergyDerivative
import Mathlib.Topology.ContinuousMap.Algebra

/-! Passing positivity of continuous evolution traces through a dense pivot. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X α K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace α] {μ : Measure α} [TopologicalSpace K] [CompactSpace K]

local notation "H" => (Lp ℝ 2 μ : Type _)

/-- If the dense energy-domain image admits a positive-part lift, a bounded
trace operator that preserves positivity on those states preserves it for
all nonnegative initial pivot data. -/
theorem ae_nonneg_pivotTrace_of_denseRange (S : X →L[ℝ] H) (hS : DenseRange S)
    (L : H →L[ℝ] C(K,H))
    (hSection : ∀ u, ∃ v, S v = S u+Lp.negPart (S u))
    (hPos : ∀ u, (∀ᵐ z ∂μ, 0 ≤ S u z) → ∀ t, ∀ᵐ z ∂μ, 0 ≤ L (S u) t z)
    (p : H) (hp : ∀ᵐ z ∂μ, 0 ≤ p z) (t : K) : ∀ᵐ z ∂μ, 0 ≤ L p t z := by
  let P (u : H) := u+Lp.negPart u
  have hP : Continuous P := continuous_id.add Lp.continuous_negPart
  have hnon (u : H) : ∀ᵐ z ∂μ, 0 ≤ P u z := by
    filter_upwards [Lp.coeFn_add u (Lp.negPart u),Lp.coeFn_negPart_eq_max u] with z hz hn
    change 0 ≤ (u+Lp.negPart u : H) z
    rw [hz,Pi.add_apply,hn]
    linarith only [le_max_left (-(u z)) (0 : ℝ)]
  have hEq (u : H) (hu : ∀ᵐ z ∂μ, 0 ≤ u z) : P u = u := by
    apply Lp.ext
    filter_upwards [hu,Lp.coeFn_add u (Lp.negPart u),Lp.coeFn_negPart_eq_max u] with z h₀ hz hn
    change (u+Lp.negPart u : H) z = _
    rw [hz,Pi.add_apply,hn,max_eq_right (neg_nonpos.mpr h₀),add_zero]
  have hzero (u : H) (hu : ∀ᵐ z ∂μ, 0 ≤ u z) : Lp.negPart u = 0 := by
    apply Lp.ext
    filter_upwards [hu,Lp.coeFn_negPart_eq_max u,Lp.coeFn_zero ℝ 2 μ] with z h₀ hz he
    rw [hz,max_eq_right (neg_nonpos.mpr h₀)]
    exact he.symm
  let R (u : H) := Lp.negPart (L (P u) t)
  have hR : Continuous R := Lp.continuous_negPart.comp
    ((ContinuousMap.evalCLM ℝ t).continuous.comp (L.continuous.comp hP))
  have hz : R p = 0 := by
    refine hS.induction ?_ (isClosed_eq hR continuous_const) p
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := hSection u
    change S v = P (S u) at hv
    change Lp.negPart (L (P (S u)) t) = 0
    rw [← hv]
    exact hzero _ (hPos v (hv ▸ hnon (S u)) t)
  change Lp.negPart (L (P p) t) = 0 at hz
  rw [hEq p hp] at hz
  filter_upwards [Lp.coeFn_negPart_eq_max (L p t),Lp.coeFn_zero ℝ 2 μ] with z h₀ h₁
  rw [hz,h₁] at h₀
  exact neg_nonpos.mp ((le_max_left (-(L p t z)) 0).trans_eq h₀.symm)

end DufetelleMath.Analysis
