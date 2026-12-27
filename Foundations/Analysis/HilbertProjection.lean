/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite Hilbert projections used to regularize the divergence equation
without changing the original initial value or spatial derivatives. -/

open Filter MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

namespace LSV

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Projection onto a finite set of Hilbert basis elements. -/
def hilbertPartialSum (b : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, (innerSL ℂ (b i)).smulRight (b i)

theorem hilbertPartialSum_apply (b : HilbertBasis ι ℂ H) (s : Finset ι) (u : H) :
    hilbertPartialSum b s u = ∑ i ∈ s, ⟪b i,u⟫_ℂ • b i := by
  simp [hilbertPartialSum]

/-- Truncating the Hilbert expansion is contractive. -/
theorem norm_hilbertPartialSum_le (b : HilbertBasis ι ℂ H) (s : Finset ι) (u : H) :
    ‖hilbertPartialSum b s u‖ ≤ ‖u‖ := by
  have h : ‖hilbertPartialSum b s u‖^2 = ∑ i ∈ s, ‖⟪b i,u⟫_ℂ‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),hilbertPartialSum_apply]
    have hn := b.orthonormal.inner_sum (fun i => ⟪b i,u⟫_ℂ) (fun i => ⟪b i,u⟫_ℂ) s
    rw [hn]
    simp only [map_sum,Complex.conj_mul',← Complex.ofReal_pow]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    (h.le.trans (b.orthonormal.sum_inner_products_le (x := u)))

/-- The projections converge to the original element along any
exhaustion of the Hilbert basis. -/
theorem tendsto_hilbertPartialSum (b : HilbertBasis ι ℂ H) (s : ℕ → Finset ι)
    (hs : Tendsto s atTop atTop) (u : H) :
    Tendsto (fun n => hilbertPartialSum b (s n) u) atTop (𝓝 u) := by
  have h := (b.hasSum_repr u).comp hs
  simpa only [Function.comp_def,hilbertPartialSum_apply,HilbertBasis.repr_apply_apply] using h

/-- Spatial Hilbert truncations converge strongly in the time L²
space. This applies to the density, both weak gradients, and both
currents along the same finite sets. -/
theorem tendsto_L2_hilbertPartialSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ι ℂ H) (s : ℕ → Finset ι) (hs : Tendsto s atTop atTop)
    (u : Lp H 2 μ) :
    Tendsto (fun n => (hilbertPartialSum b (s n)).compLpL 2 μ u) atTop (𝓝 u) := by
  let U := fun n => (hilbertPartialSum b (s n)).compLpL 2 μ u
  let f := fun n x => ‖hilbertPartialSum b (s n) (u x)-u x‖^2
  have K (n : ℕ) : ‖U n-u‖^2 = ∫ x, f n x ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
    change Complex.re (∫ x, ⟪(U n-u) x,(U n-u) x⟫_ℂ ∂μ) = _
    rw [← Complex.reCLM_apply,← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) u,(hilbertPartialSum b (s n)).coeFn_compLpL u] with x hx hx'
    change (U n-u) x = U n x-u x at hx
    change U n x = hilbertPartialSum b (s n) (u x) at hx'
    rw [hx,hx']
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hl : Tendsto (fun n => ‖U n-u‖^2) atTop (𝓝 0) := by
    simp_rw [K]
    rw [← integral_zero (α := X) (G := ℝ) (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x => 4*‖u x‖^2)
    · intro n
      exact (((hilbertPartialSum b (s n)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)).sub (Lp.aestronglyMeasurable u)).norm.pow 2
    · exact (Lp.memLp u).integrable_norm_rpow (by norm_num) (by simp) |>.const_mul 4 |>.congr
        (ae_of_all _ (fun x => by simp))
    · intro n
      refine ae_of_all _ (fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hn := (norm_sub_le (hilbertPartialSum b (s n) (u x)) (u x)).trans
        (add_le_add (norm_hilbertPartialSum_le b (s n) (u x)) le_rfl)
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
    · refine ae_of_all _ (fun x => ?_)
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((tendsto_hilbertPartialSum b s hs (u x)).sub_const (u x)).norm.pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hl

end LSV
