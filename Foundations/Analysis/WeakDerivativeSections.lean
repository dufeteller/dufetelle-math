/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Reconstruction of absolutely continuous real sections from weak
derivative identities. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

namespace LSV

private theorem compact_smooth_support_in_interval {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) :
    ∃ r : ℝ, 0 < r ∧ tsupport φ ⊆ Ioo (-r) r := by
  obtain ⟨r, hr, hs⟩ := hφ.isBounded.subset_ball_lt 0 (0 : ℝ)
  refine ⟨r, hr, fun x hx => ?_⟩
  have hh := hs hx
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hh

/-- A smooth compactly supported test with zero integral is the derivative
of a smooth compactly supported function. -/
theorem exists_compact_smooth_primitive_of_integral_zero
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hz : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ deriv ψ = φ := by
  obtain ⟨r, hr, hsup⟩ := compact_smooth_support_in_interval hK
  let ψ := fun x => ∫ y in -r..x, φ y
  have hd (x) : HasDerivAt ψ (φ x) x := (hφ.continuous.integral_hasStrictDerivAt _ _).hasDerivAt
  have hderiv : deriv ψ = φ := funext (fun x => (hd x).deriv)
  refine ⟨ψ, contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, hderiv.symm ▸ hφ⟩,
    ?_, hderiv⟩
  apply HasCompactSupport.intro isCompact_Icc
  intro x hx
  have hzero (y) (hy : y ∉ Ioo (-r) r) : φ y = 0 :=
    Function.notMem_support.mp (fun h => hy (hsup (subset_closure h)))
  rcases not_and_or.mp hx with hl | hh
  · have hxl : x < -r := lt_of_not_ge hl
    have hvan : ∀ᵐ y ∂volume.restrict (Ioc x (-r)), φ y = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hzero y (fun h => (not_lt_of_ge hy.2) h.1)
    rw [show ψ x = ∫ y in -r..x, φ y from rfl, intervalIntegral.integral_of_ge hxl.le,
      integral_eq_zero_of_ae hvan, neg_zero]
  · have hxr : r < x := lt_of_not_ge hh
    rw [show ψ x = ∫ y in -r..x, φ y from rfl,
      intervalIntegral.integral_of_le (by linarith : -r ≤ x), ← hz]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact hzero y (fun hy' => hy ⟨hy'.1, hy'.2.le.trans hxr.le⟩)

/-- A locally integrable real function with zero weak derivative is
almost everywhere constant. The normalization uses one fixed unit-mass
smooth test. -/
theorem ae_eq_constant_of_weak_derivative_zero
    (f : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, f x * deriv ψ x) = 0) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let η := b.normed volume
  have hη : ContDiff ℝ ∞ η := b.contDiff_normed
  have hηK : HasCompactSupport η := b.hasCompactSupport_normed
  have hηmass : ∫ x, η x = 1 := b.integral_normed
  let c := ∫ x, f x * η x
  have hfi (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
      Integrable (fun x => f x * ψ x) := by
    exact hf.integrable_smul_right_of_hasCompactSupport hψ.continuous hψK
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hf continuous_const.locallyIntegrable ?_⟩
  intro φ hφ hφK
  let B := ∫ x, φ x
  let φ₀ := fun x => φ x - B * η x
  have hφ₀ : ContDiff ℝ ∞ φ₀ := hφ.sub (contDiff_const.mul hη)
  have hφ₀K : HasCompactSupport φ₀ := hφK.sub (hηK.mul_left (f := fun _ => B))
  have hφ₀mass : (∫ x, φ₀ x) = 0 := by
    unfold φ₀
    rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφK)
      ((hη.continuous.integrable_of_hasCompactSupport hηK).const_mul B), integral_const_mul, hηmass, mul_one]
    exact sub_self _
  obtain ⟨ψ, hψ, hψK, hψd⟩ := exists_compact_smooth_primitive_of_integral_zero φ₀ hφ₀ hφ₀K hφ₀mass
  have hz := h ψ hψ hψK
  simp only [hψd, φ₀, mul_sub] at hz
  have hEs : Integrable (fun x => f x * (B * η x)) :=
    hfi _ (contDiff_const.mul hη) (hηK.mul_left (f := fun _ => B))
  rw [integral_sub (hfi _ hφ hφK) hEs] at hz
  have hh : (fun x => f x * (B * η x)) = fun x => B * (f x * η x) := by
    funext x
    ring
  rw [hh, integral_const_mul] at hz
  simp only [smul_eq_mul]
  rw [integral_mul_const]
  simpa only [mul_comm (φ _) (f _), B, c] using sub_eq_zero.mp hz

private theorem absolutelyContinuous_primitive_on_compact
    {D : ℝ → ℝ} (hD : LocallyIntegrable D volume) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ y in 0..x, D y) a b := by
  have hi (u v : ℝ) : IntervalIntegrable D volume u v :=
    intervalIntegrable_iff.2 ((hD.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have h := (hi a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun x =>
      (∫ y in 0..a, D y) + ∫ y in a..x, D y) a b := by
    simpa only [AbsolutelyContinuousOnInterval, dist_add_left] using h
  exact hconst.congr (fun x _ => intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a x))

/-- The derivative of a locally absolutely continuous representative satisfies
the distributional identity against every compact smooth test. -/
theorem ac_weak_derivative_test {F D : ℝ → ℝ}
    (hFac : ∀ a b, AbsolutelyContinuousOnInterval F a b)
    (hD' : ∀ᵐ x ∂volume, deriv F x = D x)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβK : HasCompactSupport β) :
    (∫ x, D x * β x) = -(∫ x, F x * deriv β x) := by
  obtain ⟨r, hr, hs⟩ := compact_smooth_support_in_interval hβK
  let a := -r
  let b := r
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hβa : β a = 0 := Function.notMem_support.mp (fun he => (lt_irrefl a) (hs (subset_closure he)).1)
  have hβb : β b = 0 := Function.notMem_support.mp (fun he => (lt_irrefl b) (hs (subset_closure he)).2)
  obtain ⟨K, hbL⟩ := (hβ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_uIcc a b) isCompact_uIcc
  have hβac : AbsolutelyContinuousOnInterval β a b := hbL.absolutelyContinuousOnInterval
  have hIBP := (hFac a b).integral_mul_deriv_eq_deriv_mul hβac
  rw [hβa, hβb, mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab] at hIBP
  have hR : (∫ x in Ioc a b, deriv F x * β x) = ∫ x, D x * β x := by
    calc
      _ = ∫ x in Ioc a b, D x * β x :=
        integral_congr_ae ((ae_restrict_of_ae hD').mono (fun x hx => by rw [hx]))
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hh : β x = 0 := Function.notMem_support.mp (fun he =>
          hx ⟨(hs (subset_closure he)).1, (hs (subset_closure he)).2.le⟩)
        rw [hh, mul_zero])
  have hL : (∫ x in Ioc a b, F x * deriv β x) = ∫ x, F x * deriv β x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh : deriv β x = 0 := Function.notMem_support.mp (fun he =>
      hx ⟨(hs (support_deriv_subset he)).1, (hs (support_deriv_subset he)).2.le⟩)
    rw [hh, mul_zero]
  rw [hR, hL] at hIBP
  linarith

/-- A locally integrable weak derivative produces the same section almost
everywhere, with an explicit absolutely continuous representative. -/
theorem weak_derivative_has_ac_representative
    (f D : ℝ → ℝ) (hf : LocallyIntegrable f volume) (hD : LocallyIntegrable D volume)
    (h : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      (∫ x, D x * β x) = -(∫ x, f x * deriv β x)) :
    ∃ c : ℝ, let F := fun x => c + ∫ y in 0..x, D y
      f =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
        ∀ᵐ x ∂volume, deriv F x = D x := by
  let F₀ := fun x => ∫ y in 0..x, D y
  have hF (a b : ℝ) : AbsolutelyContinuousOnInterval F₀ a b :=
    absolutelyContinuous_primitive_on_compact hD a b
  have hc : Continuous F₀ := by
    apply continuous_iff_continuousAt.2
    intro x
    have hmem : Icc (x - 1) (x + 1) ∈ 𝓝 x :=
      Icc_mem_nhds (by linarith) (by linarith)
    apply ((hF (x-1) (x+1)).continuousOn x (by
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩)).continuousAt
    simpa only [uIcc_of_le (by linarith : x-1 ≤ x+1)] using hmem
  have hw (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβK : HasCompactSupport β) :
      (∫ x, (f x - F₀ x) * deriv β x) = 0 := by
    have hd := ac_weak_derivative_test (F := F₀) (D := D) hF
      ((LocallyIntegrable.ae_hasDerivAt_integral hD).mono (fun _ hx => (hx 0).deriv)) β hβ hβK
    have hβd := hβ.continuous_deriv (by norm_num)
    have hβdK := hβK.deriv
    simp_rw [sub_mul]
    have hi : Integrable (fun x => f x * deriv β x) :=
      hf.integrable_smul_right_of_hasCompactSupport hβd hβdK
    have hj : Integrable (fun x => F₀ x * deriv β x) :=
      hc.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hβd hβdK
    rw [integral_sub hi hj]
    exact sub_eq_zero.mpr (neg_injective ((h β hβ hβK).symm.trans hd))
  obtain ⟨c, he⟩ := ae_eq_constant_of_weak_derivative_zero (fun x => f x - F₀ x)
    (hf.sub hc.locallyIntegrable) hw
  refine ⟨c, he.mono (fun x hx => by change f x - F₀ x = c at hx; exact sub_eq_iff_eq_add.mp hx),
    ?_, ?_⟩
  · intro a b
    simpa only [AbsolutelyContinuousOnInterval, dist_add_left] using hF a b
  · exact (LocallyIntegrable.ae_hasDerivAt_integral hD).mono (fun _ hx => ((hx 0).const_add c).deriv)

end LSV
