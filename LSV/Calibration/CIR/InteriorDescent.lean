/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSubdivision

/-!
# Selecting a first crossing inside a signed dyadic excess
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

theorem descends (hg : Bdd g) (hr : 0 < r)
    (hu : localCost z r g ≤ t*volume.real (rect z r))
    (hf : 0 < ∫ w in rect z r, f w) :
    ∃ y : Pt, rect y (r/2) ⊆ rect z r ∧ 0 < ∫ w in rect y (r/2), f w ∧
      localCost y (r/2) g ≤ 8*t*volume.real (rect y (r/2)) := by
  obtain ⟨y,hy,hh⟩ := positive_child hr hf
  have he : localCost y (r/2) g ≤ localCost z r g :=
    setIntegral_mono_set (on_compact hg.sq (rect_compact z r))
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @hy _)
  exact ⟨y,hy,hh,(he.trans hu).trans_eq (by
    rw [rect_measure z hr,rect_measure y (half_pos hr)]; ring)⟩

theorem small_energy {s : ℝ} (hg : Bdd g) (ht : 0 < t) (hs : 0 < s)
    (hu : localCost z s g ≤ t*volume.real (rect z s))
    (hc : ∀ x ∈ rect z s, ∀ y ∈ rect z s, |g y-g x| ≤ √t) :
    ∀ x ∈ rect z s, g x^2 ≤ 128*t := by
  intro x hx
  have : IsFiniteMeasure (volume.restrict (rect z s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z s).measure_lt_top⟩
  have hi := on_compact hg.sq (rect_compact z s)
  have he := integral_mono_ae (integrable_const (g x^2))
    ((hi.fun_add (integrable_const t)).const_mul 2) (by
      filter_upwards [ae_restrict_mem (rect_compact z s).measurableSet] with y hy
      have hh := sq_le_sq.mpr ((hc x hx y hy).trans (le_abs_self (√t)))
      rw [sq_sqrt ht.le] at hh
      change g x^2 ≤ 2*(g y^2+t)
      nlinarith [sq_nonneg (2*g y-g x)])
  rw [setIntegral_const,integral_const_mul,integral_add hi (integrable_const _),
    setIntegral_const,smul_eq_mul,smul_eq_mul] at he
  have hv : 0 < volume.real (rect z s) := by rw [rect_measure _ hs]; positivity
  apply le_of_mul_le_mul_left _ hv
  unfold localCost at hu
  linarith [mul_pos hv ht]

theorem descent (hg : Bdd g) (hc : Continuous g) (ht : 0 < t)
    (hr : 0 < r) (hr' : r ≤ 1) (hu : localCost z r g ≤ 8*t*volume.real (rect z r))
    (hn : ∀ w, g w^2 ≤ 128*t → f w ≤ 0) (hf : 0 < ∫ w in rect z r, f w) :
    ∃ y s, 0 < s ∧ s ≤ r ∧ rect y s ⊆ rect z r ∧ 0 < ∫ w in rect y s, f w ∧
      t*volume.real (rect y s) ≤ localCost y s g ∧
      localCost y s g ≤ 8*t*volume.real (rect y s) := by
  by_contra! h
  have H (n : ℕ) : ∃ y s, 0 < s ∧ s ≤ r ∧ s ≤ (1/2:ℝ)^n ∧
      rect y s ⊆ rect z r ∧ 0 < ∫ w in rect y s, f w ∧
      localCost y s g ≤ t*volume.real (rect y s) := by
    induction n with
    | zero =>
      refine ⟨z,r,hr,le_rfl,by simpa using hr',Subset.rfl,hf,le_of_not_ge ?_⟩
      exact fun he => (h z r hr le_rfl Subset.rfl hf he).not_ge hu
    | succ n ih =>
      obtain ⟨y,s,hs,hs',hs'',hy,h₁,h₂⟩ := ih
      obtain ⟨x,hx,h₃,h₄⟩ := descends hg hs h₂ h₁
      have hp := half_pos hs
      have hl : s/2 ≤ r := by linarith
      refine ⟨x,s/2,hp,hl,by rw [pow_succ]; linarith,hx.trans hy,h₃,le_of_not_ge ?_⟩
      exact fun he => (h x (s/2) hp hl (hx.trans hy) h₃ he).not_ge h₄
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((rect_compact z r).uniformContinuousOn_of_continuous hc.continuousOn) (√t) (sqrt_pos.mpr ht)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨y,s,hs,hs',hs'',hy,h₃,h₄⟩ := H n
  have hv := small_energy hg ht hs h₄ (by
    intro x hx w hw
    rw [← Real.dist_eq]
    refine (hd w (hy hw) x (hy hx) ?_).le
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
    have h₂ : s^2 ≤ s := by nlinarith
    exact ⟨⟨by linarith [hw.1.1,hx.1.2],by linarith [hw.1.2,hx.1.1]⟩,
      by linarith [hw.2.1,hx.2.2],by linarith [hw.2.2,hx.2.1]⟩)
  exact h₃.not_ge (integral_nonpos_of_ae ((ae_restrict_mem (rect_compact y s).measurableSet).mono
    fun w hw => ‹∀ w, g w^2 ≤ 128*t → f w ≤ 0› w (hv w hw)))

end InteriorLp

end
end LSV.Calibration.CIR
