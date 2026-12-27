/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ApproximationMarginalModulus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A uniform square-root modulus turns uniform convergence of scalar
law tests into a lower bound on interior compact price intervals. -/

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- A nonnegative bounded price test supported near a fixed center. -/
noncomputable def marginalHat (z r : ℝ) (hr : 0 ≤ r) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max 0 (r-dist x z)) (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))
    r (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le hr (sub_le_self _ dist_nonneg))

/-- The lower bound applies on a tail of the given indices, so a
refinement can retain any uniform budgets on that tail. -/
theorem marginal_lower_of_uniform_test_convergence {E : Type*}
    (p : ℕ → E → ℝ → ℝ) (q : E → ℝ → ℝ)
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hpc : ∀ n t, Continuous (p n t))
    (hqi : ∀ t, IntegrableOn (q t) (Icc (-(R+1)) (R+1)))
    (hq : ∀ t x, x ∈ Icc (-(R+1)) (R+1) → c ≤ q t x)
    (hmod : ∀ e > 0, ∃ r > 0, ∀ᶠ n in atTop, ∀ t x y,
      x ∈ Icc (-(R+1)) (R+1) → y ∈ Icc (-(R+1)) (R+1) → dist x y < r →
        |Real.sqrt (p n t x)-Real.sqrt (p n t y)| < e)
    (hconv : ∀ f : ℝ →ᵇ ℝ, (∀ x ∉ Icc (-(R+1)) (R+1), f x = 0) →
      TendstoUniformly (fun n t => ∫ x in Icc (-(R+1)) (R+1), p n t x*f x)
        (fun t => ∫ x in Icc (-(R+1)) (R+1), q t x*f x) atTop) :
    ∀ᶠ n in atTop, ∀ t x, x ∈ Icc (-R) R → c/4 ≤ p n t x := by
  classical
  let J := Icc (-R) R
  let K := Icc (-(R+1)) (R+1)
  have he : 0 < Real.sqrt c/4 := div_pos (Real.sqrt_pos.mpr hc) (by norm_num)
  obtain ⟨r₀,hr₀,hmod⟩ := hmod _ he
  let r := min (r₀/3) (1/2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr₁ : r ≤ (1/2 : ℝ) := min_le_right _ _
  have hr₂ : r ≤ r₀/3 := min_le_left _ _
  have hJ : J ⊆ K := Icc_subset_Icc (by linarith) (by linarith)
  have hcover : J ⊆ ⋃ z : J, Metric.ball (z : ℝ) r := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self hr⟩
  obtain ⟨Z,hZ⟩ := isCompact_Icc.elim_finite_subcover (fun z : J => Metric.ball (z : ℝ) r)
    (fun _ => Metric.isOpen_ball) hcover
  let f := fun z : J => marginalHat (z : ℝ) r hr.le
  let m := fun z : J => ∫ x in K, f z x
  have hf (z : J) (x : ℝ) : f z x = max 0 (r-dist x (z : ℝ)) := rfl
  have hf₀ (z : J) (x : ℝ) : 0 ≤ f z x := le_max_left _ _
  have hBall (z : J) : Metric.ball (z : ℝ) r ⊆ K := by
    intro x hx
    have hh := Metric.mem_ball.mp hx
    rw [Real.dist_eq] at hh
    have hd := abs_lt.mp hh
    obtain ⟨hz₁,hz₂⟩ := z.property
    exact ⟨by linarith only [hd.1,hz₁,hr₁],by linarith only [hd.2,hz₂,hr₁]⟩
  have hZero (z : J) (x : ℝ) (hx : x ∉ K) : f z x=0 := by
    rw [hf,max_eq_left]
    exact sub_nonpos.mpr (le_of_not_gt (fun h => hx (hBall z (Metric.mem_ball.mpr h))))
  have hpos (z : J) : 0 < m z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (hf₀ z))
      (f z).continuous.integrableOn_Icc).2
    have hs : Metric.ball (z : ℝ) r ⊆ Function.support (f z) ∩ K := by
      intro x hx
      refine ⟨?_,hBall z hx⟩
      rw [Function.mem_support,hf]
      exact ((sub_pos.mpr (Metric.mem_ball.mp hx)).trans_le (le_max_right _ _)).ne'
    exact (Metric.measure_ball_pos volume z.val hr).trans_le (measure_mono hs)
  have htest (z : J) : ∀ᶠ n in atTop, ∀ t,
      dist (∫ x in K, q t x*f z x) (∫ x in K, p n t x*f z x) < c/4*m z :=
    Metric.tendstoUniformly_iff.mp (hconv (f z) (hZero z)) _ (by have := hpos z; positivity)
  have htests : ∀ᶠ n in atTop, ∀ z ∈ Z, ∀ t,
      dist (∫ x in K, q t x*f z x) (∫ x in K, p n t x*f z x) < c/4*m z :=
    (Filter.eventually_all_finset Z).mpr (fun z _ => htest z)
  filter_upwards [hmod,htests] with n hn ht
  intro t x hx
  by_contra! hbad
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hZ hx)
  have hbound (y : ℝ) (hy : y ∈ K) : p n t y*f z y ≤ (3*c/4)*f z y := by
    by_cases hzy : y ∈ Metric.ball (z : ℝ) r
    · have hdist : dist x y < r₀ := by
        have hxy := (dist_triangle x (z : ℝ) y)
        rw [dist_comm (z : ℝ) y] at hxy
        have h₁ := Metric.mem_ball.mp hxz
        have h₂ := Metric.mem_ball.mp hzy
        linarith only [hxy,h₁,h₂,hr₂,hr₀]
      have hnear := abs_lt.mp (hn t x y (hJ hx) hy hdist)
      have hs : Real.sqrt (p n t x) ≤ Real.sqrt c/2 := by
        rw [show Real.sqrt c/2 = Real.sqrt (c/4) by
          rw [Real.sqrt_div hc.le]; norm_num]
        exact Real.sqrt_le_sqrt hbad.le
      have hyb : Real.sqrt (p n t y) ≤ 3*Real.sqrt c/4 := by linarith only [hs,hnear.1]
      have hp : p n t y ≤ 3*c/4 := by
        by_cases hy₀ : 0 ≤ p n t y
        · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hyb 2
          rw [Real.sq_sqrt hy₀] at hh
          have he : (3*Real.sqrt c/4)^2 = 9*c/16 := by
            rw [div_pow,mul_pow,Real.sq_sqrt hc.le]; ring
          rw [he] at hh
          linarith only [hh,hc]
        · linarith only [hy₀,hc]
      exact mul_le_mul_of_nonneg_right hp (hf₀ z y)
    · have hh : f z y = 0 := by
        rw [hf,max_eq_left]
        exact sub_nonpos.mpr (le_of_not_gt (fun h => hzy (Metric.mem_ball.mpr h)))
      rw [hh,mul_zero,mul_zero]
  have hi : IntegrableOn (fun y => q t y*f z y) K := (hqi t).mul_bdd
    (f z).continuous.aestronglyMeasurable (ae_of_all _ (f z).norm_coe_le_norm)
  have h₁ : c*m z ≤ ∫ y in K, q t y*f z y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((f z).continuous.integrableOn_Icc.const_mul c) hi
      measurableSet_Icc (fun y hy => mul_le_mul_of_nonneg_right (hq t y hy) (hf₀ z y))
  have h₂ : (∫ y in K, p n t y*f z y) ≤ (3*c/4)*m z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hpc n t).mul (f z).continuous).integrableOn_Icc
      ((f z).continuous.integrableOn_Icc.const_mul _) measurableSet_Icc hbound
  have hh := ht z hz t
  rw [Real.dist_eq] at hh
  linarith only [h₁,h₂,(abs_lt.mp hh).2]

end LSV
