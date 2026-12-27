/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Envelope

/-!
# An integral rule along the diagonal

One coordinate may have only a measurable rate. The proof uses
increments on horizontal and vertical segments and a uniform bound
on the error of freezing the other coordinate. No pointwise temporal
differentiation of a weak equation is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

def NearDiagonal (G : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist t s < δ →
    |G s t - G s s| ≤ ε

theorem NearDiagonal.of_continuous {G : ℝ → ℝ → ℝ} {a b : ℝ}
    (hc : Continuous (Function.uncurry G)) : NearDiagonal G a b := by
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hc.continuousOn (s := Icc a b ×ˢ Icc a b))) ε hε
  refine ⟨δ,hδ,fun s hs t ht hd => ?_⟩
  have hh := hu (s,t) ⟨hs,ht⟩ (s,s) ⟨hs,hs⟩ (by simp [Prod.dist_eq,hd])
  exact (Real.dist_eq _ _ ▸ hh.le)

theorem diagonal_increment {a b : ℝ} (hab : a ≤ b) (F G H : ℝ → ℝ → ℝ)
    (hi : ∀ u ∈ Icc a b, IntegrableOn (fun r => G r u) (Icc a b) ∧
      IntegrableOn (fun r => H r u) (Icc a b))
    (hd : IntegrableOn (fun r => G r r + H r r) (Icc a b))
    (hG : NearDiagonal G a b) (hH : NearDiagonal H a b)
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      F t s - F s s = ∫ r in Ioc s t, G r s)
    (hinc' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      F t t - F t s = ∫ r in Ioc s t, H r t) :
    ∀ x ∈ Icc a b, F x x - F a a = ∫ r in Ioc a x, G r r + H r r := by
  intro x hx
  let K := fun s => F s s - ∫ r in Ioc a s, G r r + H r r
  have he : |K x - K a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let η := ε / (b-a+1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ,hδ,hg⟩ := hG (η/2) (half_pos hη)
    obtain ⟨ρ,hρ,hh⟩ := hH (η/2) (half_pos hη)
    have hle : η * (x-a) ≤ 0+ε := by
      have hb := mul_le_mul_of_nonneg_left (show x-a ≤ b-a+1 by linarith [hx.2]) hη.le
      unfold η at *
      rw [div_mul_cancel₀ _ (by linarith : b-a+1 ≠ 0)] at hb
      simpa only [zero_add] using hb
    refine (increment_from_local hx.1 (lt_min hδ hρ) K ?_).trans hle
    intro s hs t ht hst hsmall
    have hs' : s ∈ Icc a b := ⟨hs.1,hs.2.trans hx.2⟩
    have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans hx.2⟩
    have hsub : Ioc s t ⊆ Icc a b := fun _ h => ⟨hs.1.trans h.1.le,h.2.trans ht'.2⟩
    have hg' := (hi _ hs').1.mono_set hsub
    have hh' := (hi _ ht').2.mono_set hsub
    have hi' : IntegrableOn (fun r => G r s + H r t) (Ioc s t) := hg'.add hh'
    have hdiff : K t - K s = ∫ r in Ioc s t, (G r s + H r t) - (G r r + H r r) := by
      rw [integral_sub hi' (hd.mono_set hsub),integral_add hg' hh',
        ← hinc _ hs' _ ht' hst,← hinc' _ hs' _ ht' hst,← primitive_increment hd hs' ht' hst]
      unfold K
      ring
    rw [hdiff,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hc : IntegrableOn (fun _ : ℝ => η) (Ioc s t) := integrableOn_const measure_Ioc_lt_top.ne
    have hpt (r : ℝ) (hr : r ∈ Ioc s t) :
        ‖(G r s + H r t) - (G r r + H r r)‖ ≤ η := by
      obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hsmall
      have h₁ := hg r (hsub hr) s hs' (by
        rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩)
      have h₂ := hh r (hsub hr) t ht' (by
        rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩)
      rw [Real.norm_eq_abs,add_sub_add_comm]
      exact (abs_add_le _ _).trans (by linarith)
    have hbound := setIntegral_mono_on (hi'.sub (hd.mono_set hsub)).norm hc measurableSet_Ioc hpt
    rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst),
      smul_eq_mul,mul_comm] at hbound
    exact hbound
  have hh := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  unfold K at hh
  rw [Ioc_self,setIntegral_empty,sub_zero] at hh
  linarith

end
end LSV.Interval
