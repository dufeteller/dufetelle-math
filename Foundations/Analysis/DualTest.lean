/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotTraceMap
import Foundations.Analysis.VectorPrimitiveAbsoluteContinuity

/-! Integration of a zero-trace equation against a moving pivot test. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem dual_test_deriv {a : ℝ → V →L[ℝ] ℝ} {p : ℝ → V} {t : ℝ}
    {w : V →L[ℝ] ℝ} (ha : HasDerivAt a w t) (hp : ContinuousAt p t)
    {c : ℝ} (hc : HasDerivAt (fun s => a t (p s)) c t) :
    HasDerivAt (fun s => a s (p s)) (w (p t)+c) t := by
  have h := (hasDerivAt_iff_tendsto_slope.mp ha).prodMk_nhds
    (hp.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ)))
  have cont : Continuous (fun b : (V →L[ℝ] ℝ) × V => b.1 b.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₀ : Tendsto (fun s => slope a t s (p s)) (𝓝[≠] t) (𝓝 (w (p t))) :=
    (cont.tendsto _).comp h
  refine hasDerivAt_iff_tendsto_slope.mpr ((h₀.add (hasDerivAt_iff_tendsto_slope.mp hc)).congr ?_)
  intro s
  simp only [slope_def_module, smul_apply, sub_apply,
    ← smul_add, sub_add_sub_cancel]

private theorem ac_of_sum_control {U W : Type*} [PseudoMetricSpace U] [PseudoMetricSpace W]
    {a b : ℝ} {f : ℝ → U} {g : ℝ → W} {q : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b)
    (hc : ∀ s ∈ [[a,b]], ∀ t ∈ [[a,b]], dist (q s) (q t) ≤ dist (f s) (f t) + dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval q a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf hg ⊢
  intro ε he
  obtain ⟨d,hd,hf'⟩ := hf (ε/2) (half_pos he)
  obtain ⟨r,hr,hg'⟩ := hg (ε/2) (half_pos he)
  refine ⟨min d r,lt_min hd hr,fun E hE hlen => ?_⟩
  have h := add_lt_add (hf' E hE (hlen.trans_le (min_le_left _ _)))
    (hg' E hE (hlen.trans_le (min_le_right _ _)))
  rw [add_halves,← Finset.sum_add_distrib] at h
  exact lt_of_le_of_lt (Finset.sum_le_sum (fun i hi =>
    hc _ (hE.1 i hi).1 _ (hE.1 i hi).2)) h

private theorem ac_dual_test {a : ℝ → V →L[ℝ] ℝ} {p : ℝ → V} {T C : ℝ}
    (hT : 0 ≤ T) (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hp : ContinuousOn p (Icc 0 T))
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖a t (p s) - a t (p t)‖ ≤ C * ‖s-t‖) :
    AbsolutelyContinuousOnInterval (fun s => a s (p s)) 0 T := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hi : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 T :=
    (contDiffOn_id : ContDiffOn ℝ 1 (fun t : ℝ => t) _).absolutelyContinuousOnInterval
  refine ac_of_sum_control (ha.const_smul M) (hi.const_mul C) ?_
  rw [uIcc_of_le hT]
  intro s hs t ht
  simp only [dist_eq_norm,← smul_sub, norm_smul,← mul_sub,norm_mul]
  calc
    _ ≤ ‖(a s - a t) (p s)‖ + ‖a t (p s) - a t (p t)‖ := by
      rw [sub_apply]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      refine add_le_add ?_ ((h s hs t ht).trans (mul_le_mul_of_nonneg_right
        (le_abs_self C) (norm_nonneg _)))
      rw [mul_comm ‖M‖]
      exact ((a s-a t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_abs_self M)) (norm_nonneg _))

/-- Integrating the derivative of a moving dual pairing. A bound on the
pairing with a fixed dual value suffices for absolute continuity. -/
theorem dual_test_balance {a : ℝ → V →L[ℝ] ℝ} {p : ℝ → V} {T C : ℝ} (b : ℝ → ℝ)
    (hT : 0 ≤ T) (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hp : ContinuousOn p (Icc 0 T))
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖a t (p s) - a t (p t)‖ ≤ C * ‖s-t‖)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ w : V →L[ℝ] ℝ, HasDerivAt a w t ∧
        HasDerivAt (fun s => a t (p s)) (b t - w (p t)) t) :
    IntegrableOn b (Ioc 0 T) ∧ ∀ t ∈ Icc 0 T, a t (p t) - a 0 (p 0) = ∫ s in Ioc 0 t, b s := by
  let q := fun t => a t (p t)
  have hc : AbsolutelyContinuousOnInterval q 0 T := ac_dual_test hT ha hp h
  have he : deriv q =ᵐ[volume.restrict (Ioo 0 T)] b := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with s hs hs'
    obtain ⟨w,hw,hw'⟩ := hs
    have hcp := hp.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hs') Ioo_subset_Icc_self)
    exact (dual_test_deriv hw hcp hw').deriv.trans (add_sub_cancel _ _)
  rw [restrict_Ioo_eq_restrict_Ioc] at he
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    hc.intervalIntegrable_deriv).congr he,?_⟩
  intro t ht
  have hi : AbsolutelyContinuousOnInterval q 0 t :=
    hc.mono (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2)
  rw [← show q t - q 0 = a t (p t) - a 0 (p 0) from rfl,
    ← hi.integral_deriv_eq_sub,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right ht.2) le_rfl)))

/-- A conserved pairing with a moving test. The test is continuous in
the energy space. Only the pairing against the state at a fixed date
requires a time derivative. -/
theorem dual_test_constant_of_cancellation {a : ℝ → V →L[ℝ] ℝ} {p : ℝ → V} {T C : ℝ}
    (hT : 0 ≤ T) (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hp : ContinuousOn p (Icc 0 T))
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖a t (p s) - a t (p t)‖ ≤ C * ‖s-t‖)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ w : V →L[ℝ] ℝ, HasDerivAt a w t ∧
        HasDerivAt (fun s => a t (p s)) (-w (p t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    a t (p t) = a 0 (p 0) := by
  have hi := (dual_test_balance (fun _ => 0) hT ha hp h (by simpa only [zero_sub] using hd)).2 t ht
  rw [integral_zero] at hi
  exact sub_eq_zero.mp hi

end DufetelleMath.Analysis
