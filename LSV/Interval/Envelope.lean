/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# An integral rule for a varying maximizer

Freeze the maximizing parameter once at each end of a short interval.
The two inequalities sandwich the increment. The argument does not
differentiate the maximizing curve or select exceptional sets of times
along its graph.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem increment_from_local {a b δ η : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (F : ℝ → ℝ)
    (hl : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t-s < δ →
      |F t - F s| ≤ η * (t-s)) :
    |F b - F a| ≤ η * (b-a) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/(δ/2))
  have h (n : ℕ) (x : ℝ) (hx : x ∈ Icc a b) (hn : x-a ≤ (n:ℝ)*(δ/2)) :
      |F x - F a| ≤ η * (x-a) := by
    induction n generalizing x with
    | zero =>
      have he : x = a := by simp only [Nat.cast_zero,zero_mul] at hn; linarith [hx.1]
      simp [he]
    | succ n ih =>
      let y := max a (x-δ/2)
      have hy : y ≤ x := max_le hx.1 (by linarith)
      have hy' : y ∈ Icc a b := ⟨le_max_left _ _,hy.trans hx.2⟩
      have hy'' : y-a ≤ (n:ℝ)*(δ/2) := by
        rw [sub_le_iff_le_add]
        apply max_le
        · exact le_add_of_nonneg_left (by positivity)
        · rw [Nat.cast_succ,add_mul,one_mul] at hn
          linarith
      have hxy : x-y < δ := by linarith [show x-δ/2 ≤ y from le_max_right _ _]
      exact (abs_sub_le (F x) (F y) (F a)).trans
        ((add_le_add (hl _ hy' _ hx hy hxy) (ih _ hy' hy'')).trans_eq (by ring))
  exact h N b (right_mem_Icc.mpr hab) ((div_lt_iff₀ (half_pos hδ)).mp hN).le

theorem primitive_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ} {f : ℝ → E} (hi : IntegrableOn f (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∫ x in Ioc a t, f x) - (∫ x in Ioc a s, f x) = ∫ x in Ioc s t, f x := by
  have ha := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
    (hi.mono_set (fun _ hx => ⟨hx.1.le,hx.2.trans hs.2⟩))
  have hb := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (hi.mono_set (fun _ hx => ⟨hs.1.trans hx.1.le,hx.2.trans ht.2⟩))
  rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le hs.1,
    ← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_add_adjacent_intervals ha hb,
    add_sub_cancel_left]

/-- The assumptions about R need only hold on the range of the
maximizer. Uniform control of the error under freezing suffices. -/
theorem integral_envelope {E : Type*} {a b : ℝ} (hab : a ≤ b)
    (F R : ℝ → E → ℝ) (θ : ℝ → E)
    (hmax : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, F t (θ u) ≤ F t (θ t))
    (hfix : ∀ u ∈ Icc a b, IntegrableOn (fun s => R s (θ u)) (Icc a b) ∧
      ∀ t ∈ Icc a b, F t (θ u) - F a (θ u) = ∫ s in Ioc a t, R s (θ u))
    (hi : IntegrableOn (fun s => R s (θ s)) (Icc a b))
    (hl : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      dist u s < δ → |R s (θ u) - R s (θ s)| ≤ η) :
    F b (θ b) - F a (θ a) = ∫ s in Ioc a b, R s (θ s) := by
  let G (t : ℝ) := F t (θ t) - ∫ s in Ioc a t, R s (θ s)
  have he : |G b - G a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let η := ε / (b-a+1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ,hδ,hu⟩ := hl η hη
    have hb : η * (b-a) ≤ 0 + ε := by
      have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (a := b-a) zero_le_one) hη.le
      unfold η at *
      rw [div_mul_cancel₀ _ (by linarith : b-a+1 ≠ 0)] at hh
      simpa only [zero_add] using hh
    refine (increment_from_local hab hδ G ?_).trans hb
    intro s hs t ht hst hd
    let J := ∫ r in Ioc s t, R r (θ r)
    have hsub : Ioc s t ⊆ Icc a b := fun _ hx => ⟨hs.1.trans hx.1.le,hx.2.trans ht.2⟩
    have hclose (u : ℝ) (huw : u ∈ Icc s t) :
        |F t (θ u) - F s (θ u) - J| ≤ η * (t-s) := by
      have hau : u ∈ Icc a b := ⟨hs.1.trans huw.1,huw.2.trans ht.2⟩
      obtain ⟨hiu,heq⟩ := hfix _ hau
      have hdif : F t (θ u) - F s (θ u) = ∫ r in Ioc s t, R r (θ u) := by
        rw [← primitive_increment hiu hs ht hst, ← heq t ht, ← heq s hs]
        ring
      rw [hdif]
      unfold J
      rw [← integral_sub (hiu.mono_set hsub) (hi.mono_set hsub), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hcst : IntegrableOn (fun _ : ℝ => η) (Ioc s t) :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hpt (r : ℝ) (hr : r ∈ Ioc s t) : ‖R r (θ u) - R r (θ r)‖ ≤ η := by
        rw [Real.norm_eq_abs]
        have hdist : dist u r < δ := by
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [hr.2,huw.1],by linarith [hr.1,huw.2]⟩
        exact hu r (hsub hr) u hau hdist
      have hh := setIntegral_mono_on ((hiu.mono_set hsub).sub (hi.mono_set hsub)).norm
        hcst measurableSet_Ioc hpt
      rw [setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hst),
        smul_eq_mul,mul_comm] at hh
      exact hh
    have hlo := (abs_le.mp (hclose s (left_mem_Icc.mpr hst))).1
    have hhi := (abs_le.mp (hclose t (right_mem_Icc.mpr hst))).2
    have hinc : G t - G s = F t (θ t) - F s (θ s) - J := by
      unfold G J
      rw [← primitive_increment hi hs ht hst]
      ring
    rw [hinc]
    exact abs_le.mpr ⟨by linarith [hmax t ht s hs], by linarith [hmax s hs t ht]⟩
  have h := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  unfold G at h
  rw [Ioc_self, setIntegral_empty,sub_zero] at h
  linarith

end
end LSV.Interval
