/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Discount

/-!
# From the entry estimate to a uniform budget on the entire horizon
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

variable (u : ℝ → ι → ℝ)
variable (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
  (hs : J.Solves u J.D.T) {k : ℝ} {r g : ℝ → ℝ}
  (hk : 0 ≤ k) (hr : IntegrableOn r (Ioc 0 J.D.T)) (mg : Measurable g)
  (hg : ∀ s, 0 ≤ g s)
  (h : ∀ᵐ s ∂volume.restrict (Ioc 0 J.D.T), ∀ ht : s ∈ Ioc 0 J.D.T,
    J.flux u ⟨s,ht⟩ + g s ≤ k * J.spending u ⟨s,ht⟩ + r s)

include hQ hu hs hk hr mg hg h in
theorem initial_discount (h₀ : u 0 = J.A.initial μ) (hμ : J.A.U.Initial μ) (b : J.D.Time) :
    IntegrableOn g (Ioc 0 b.val) ∧
    J.stock u b/2 + (∫ s in Ioc 0 b.val, g s) ≤ J.D.allowance J.A.P J.A.U μ J.m k r := by
  obtain ⟨η,hη,he⟩ := J.entry hu h₀ hμ zero_lt_one
  let a (n : ℕ) := min b.val η / (n+1:ℝ)
  have hp (n : ℕ) : 0 < a n := div_pos (lt_min b.2.1 hη) (by positivity)
  have ha (n : ℕ) : a n ≤ min b.val η :=
    div_le_self (lt_min b.2.1 hη).le (by simp)
  have ht (n : ℕ) := (ha n).trans (min_le_left _ _)
  have hlim : Tendsto a atTop (nhds 0) := by
    simpa only [a,mul_zero,mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min b.val η)
  have hi (n : ℕ) : IntegrableOn g (Icc (a n) b.val) ∧
      J.stock u b/2 + (∫ s in Ioc (a n) b.val, g s) ≤ J.D.allowance J.A.P J.A.U μ J.m k r := by
    let t : J.D.Time := ⟨a n,hp n,(ht n).trans b.2.2⟩
    obtain ⟨hi,hh⟩ := J.discount u hQ hu hs hk hr mg hg h t b (ht n)
    have h₁ := (J.stock_bounds u b).2.2
    have h₂ : J.level u t ≤ (∫ z, J.A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + 1 +
        J.D.offset J.A.P J.m := by
      rw [level,extend,dite_eq_left t.property]
      exact add_le_add_left (he t ((ha n).trans (min_le_right _ _))) _
    have h₃ : (∫ s in Ioc t.val b.val, |r s|) ≤ ∫ s in Ioc 0 J.D.T, |r s| :=
      setIntegral_mono_set hr.abs (ae_of_all _ fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hx => ⟨t.2.1.trans hx.1,hx.2.trans b.2.2⟩)
    refine ⟨hi,(add_le_add_left h₁ _).trans (hh.trans ?_)⟩
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left b.2.2 (by positivity)))
      (add_le_add h₂ h₃) (add_nonneg (J.level_nonneg u t)
        (integral_nonneg (fun _ => abs_nonneg _))) (exp_pos _).le
  have hpos := div_nonneg ((J.stock_bounds u b).1.trans (J.stock_bounds u b).2.1) two_pos.le
  have hj : IntegrableOn g (Ioc 0 b.val) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (fun n => (hi n).1.mono_set Ioc_subset_Icc_self) hlim (I := J.D.allowance J.A.P J.A.U μ J.m k r) ?_
    refine Eventually.of_forall fun n => ?_
    simp_rw [Real.norm_of_nonneg (hg _)]
    exact (le_add_of_nonneg_left hpos).trans (hi n).2
  have hconv : Tendsto (fun n => ∫ s in Ioc (a n) b.val, g s) atTop
      (nhds (∫ s in Ioc 0 b.val, g s)) := by
    have hu := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 b.val))
      (F := fun n => (Ioc (a n) b.val).indicator g) (f := g) (fun s => ‖g s‖)
      (fun n => (hj.indicator measurableSet_Ioc).aestronglyMeasurable) hj.norm
      (fun n => ae_of_all _ fun s => norm_indicator_le_norm_self _ _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
        apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (gt_mem_nhds h'.1)] with n hn
        exact (indicator_of_mem (show s ∈ Ioc (a n) b.val from ⟨hn,h'.2⟩) g).symm)
    apply hu.congr' (Eventually.of_forall fun n => ?_)
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
      (Ioc_subset_Ioc_left (hp n).le)]
  exact ⟨hj,le_of_tendsto (hconv.const_add _) (Eventually.of_forall fun n => (hi n).2)⟩

end Scheme

end
end LSV.Calibration.CIR
