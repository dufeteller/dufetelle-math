/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.OscillationExcess

/-!
# From a quadratic BMO estimate to every finite power by dyadic descent
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {p K : ℝ} {g : Field} {z : Pt} {r : ℝ}

theorem excess_small (hg : Continuous g) (hp : 1 ≤ p) (hK : 0 ≤ K) (hr : 0 < r)
    (hu : ∀ x ∈ rect z r, ∀ y ∈ rect z r, |g y-g x| ≤ 1) : ¬ Excess p K g z r := by
  rintro ⟨b,hb,h⟩
  have ht := threshold_le hK p
  have hD := zero_le_one.trans (cap_ge hK hp)
  have he (x : Pt) (hx : x ∈ rect z r) : expense p K g b x ≤ 0 := by
    have hh : (∫ y in rect z r, (g y-g x)^2) ≤ threshold K p * volume.real (rect z r) := by
      have hi := ((hg.sub (continuous_const (y := g x))).pow 2).continuousOn.integrableOn_compact
        (μ := volume) (rect_compact z r)
      have : IsFiniteMeasure (volume.restrict (rect z r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (rect_compact z r).measure_lt_top⟩
      have h₀ := integral_mono_ae hi (integrable_const (1:ℝ))
        ((ae_restrict_mem (rect_compact z r).measurableSet).mono fun y hy =>
          show (g y-g x)^2 ≤ 1 by nlinarith [sq_abs (g y-g x),hu x hx y hy,abs_nonneg (g y-g x)])
      rw [setIntegral_const,smul_eq_mul,mul_one] at h₀
      exact h₀.trans (le_mul_of_one_le_left measureReal_nonneg (by linarith))
    have hb' := hb.trans (mul_le_mul_of_nonneg_right
      (show threshold K p ≤ 8*threshold K p by linarith) measureReal_nonneg)
    unfold expense power
    linarith only [point_control hg hp hr hb' hh,mul_nonneg hD (sq_nonneg (g x-b))]
  exact h.not_ge (integral_nonpos_of_ae ((ae_restrict_mem (rect_compact z r).measurableSet).mono he))

theorem excess_child (hg : Continuous g) (hp : 1 ≤ p) (hK : 0 ≤ K) (hr : 0 < r)
    (h : Excess p K g z r)
    (hb : ∀ y, rect y (r/2) ⊆ rect z r → ∃ b, localCost y (r/2) (centered b g) ≤
      K*volume.real (rect y (r/2))) :
    ∃ y : Pt, rect y (r/2) ⊆ rect z r ∧ Excess p K g y (r/2) := by
  obtain ⟨b,hb',he⟩ := h
  obtain ⟨y,hy,hy'⟩ := positive_child (expense_cont hg hp K b) hr he
  refine ⟨y,hy,?_⟩
  by_cases hh : localCost y (r/2) (centered b g) ≤ threshold K p * volume.real (rect y (r/2))
  · exact ⟨b,hh,hy'⟩
  obtain ⟨c,hc⟩ := hb y hy
  have hr' : 0 < r/2 := by positivity
  refine change_center hg hp hK hr' ?_ (lt_of_not_ge hh) hc hy'
  have hi := ((hg.sub (continuous_const (y := b))).pow 2).continuousOn.integrableOn_compact
    (μ := volume) (rect_compact z r)
  have hm : localCost y (r/2) (centered b g) ≤ localCost z r (centered b g) :=
    setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @hy _)
  exact (hm.trans hb').trans_eq (by rw [rect_measure z hr,rect_measure y hr']; ring)

/-- The starting center is arbitrary as long as it meets the same L² bound.
Each dyadic child has a time side one fourth as long and a spatial side
one half as long. A positive excess would persist down to arbitrarily
small scales, contradicting uniform continuity. -/
theorem john_nirenberg (hg : Continuous g) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hb : ∀ y s, 0 < s → s ≤ r → rect y s ⊆ rect z r → ∃ b,
      localCost y s (centered b g) ≤ K * volume.real (rect y s))
    {b : ℝ} (h₀ : localCost z r (centered b g) ≤ K * volume.real (rect z r)) :
    (∫ w in rect z r, power p g b w) ≤ cap K p * (K+1) * volume.real (rect z r) := by
  by_contra! h
  have h₁ : Excess p K g z r := by
    refine ⟨b,h₀.trans (mul_le_mul_of_nonneg_right
      (by linarith [threshold_le hK p]) measureReal_nonneg),?_⟩
    rw [expense_integral hg hp]
    linarith only [h,mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans (cap_ge hK hp))]
  have hh (n : ℕ) : ∃ y s, 0 < s ∧ s ≤ r ∧ s ≤ (1/2:ℝ)^n ∧
      rect y s ⊆ rect z r ∧ Excess p K g y s := by
    induction n with
    | zero => exact ⟨z,r,hr,le_rfl,by simpa using hr',Subset.rfl,h₁⟩
    | succ n ih =>
      obtain ⟨y,s,hs,hs',hs'',hy,h₃⟩ := ih
      have h₄ : 0 < s/2 := by positivity
      have h₅ : s/2 ≤ r := by linarith
      obtain ⟨x,hx,hx'⟩ := excess_child hg hp hK hs h₃ (fun x hx =>
        hb x _ h₄ h₅ (hx.trans hy))
      exact ⟨x,s/2,h₄,h₅,by rw [pow_succ]; linarith,hx.trans hy,hx'⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((rect_compact z r).uniformContinuousOn_of_continuous hg.continuousOn) 1 one_pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨y,s,hs,hs',hs'',hy,h₃⟩ := hh n
  refine excess_small hg hp hK hs (fun x hx w hw => ?_) h₃
  rw [← Real.dist_eq]
  refine (hu w (hy hw) x (hy hx) ?_).le
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
  have h₂ : s^2 ≤ s := by nlinarith
  exact ⟨⟨by linarith [hw.1.1,hx.1.2],by linarith [hw.1.2,hx.1.1]⟩,
    by linarith [hw.2.1,hx.2.2],by linarith [hw.2.2,hx.2.1]⟩

end
end LSV.Calibration.V5.Parabolic
