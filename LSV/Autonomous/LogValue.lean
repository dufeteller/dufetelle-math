/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.FibreLog

/-!
# Uniform integrability of logarithmic normalizers
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

theorem power_le_one_add_sq (hr : 1 < r) (hs : r < 2) (x : ℝ) :
    |x|^r ≤ 1 + x^2 := by
  rcases le_total |x| 1 with h|h
  · exact (Real.rpow_le_one (abs_nonneg _) h (by linarith : 0 ≤ r)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have he := Real.rpow_le_rpow_of_exponent_le h hs.le
  rw [Real.rpow_two,sq_abs] at he
  exact he.trans (le_add_of_nonneg_left zero_le_one)

private theorem log_sq_aux {z : ℝ} (hz : 1 ≤ z) : log z ^ 2 ≤ 4*z := by
  have hp := zero_le_one.trans hz
  have h := Real.log_le_rpow_div hp (show 0 < (1:ℝ)/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  nlinarith [Real.sq_sqrt hp, Real.log_nonneg hz,Real.sqrt_nonneg z]

theorem Bounds.fibre_log_bound (B : Bounds P D) (hr : B.Allows r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fibre P) (x : ℝ),
      |log (d.mean m.t x m.law)|^r ≤ C * ∫ y, P.R (m.t,y) ∂m.law := by
  obtain ⟨C,hC,h⟩ := B.powers B.h B.one_lt B.lt_max
  obtain ⟨M,hM,hm⟩ := P.anchor_bound
  obtain ⟨L,hL,hl⟩ := d.normalized
  obtain ⟨K,hK,hk⟩ := B.variance_growth
  obtain ⟨_,_,hn⟩ := B.normalized_moments B.h B.one_lt B.lt_max
  let G := 1+K+(1+C*(M+1))*L
  have hg : 0 < G := by unfold G; positivity
  refine ⟨1+4*G,by positivity,fun m x => ?_⟩
  let t := m.t
  have ht := m.ht
  obtain ⟨hv,hi,hp,_⟩ := hn t ht x m.law inferInstance m.supported m.integrable_R
  have h1 (y : ℝ) (hy : y ∈ d.I) : 1 ≤ P.R (t,y) :=
    (P.one_le ht hy).trans (P.upper _ ht _ hy)
  have he : ∀ᵐ y ∂m.law, d.fibre t x y + (d.fibre t x y)⁻¹ ≤ G * P.R (t,y) := by
    filter_upwards [m.supported] with y hy
    have ha := d.V_pos t ht x d.anchor d.anchor_mem
    have hv' := d.V_pos t ht x y hy
    have hh := (le_add_of_nonneg_left (Real.rpow_nonneg
      (d.eta_pos t ht x d.anchor d.anchor_mem).le (-2*B.h))).trans
        (h t ht x d.anchor d.anchor_mem y hy)
    have hq : d.V (t,x,d.anchor) / d.V (t,x,y) ≤ (1+C*(M+1))*P.R (t,y) := by
      have hh' : P.R (t,d.anchor)+P.R (t,y) ≤ (M+1)*P.R (t,y) := by
        nlinarith [hm t ht,h1 y hy]
      have huv := hh.trans (mul_le_mul_of_nonneg_left hh' hC.le)
      rcases le_total (d.V (t,x,d.anchor) / d.V (t,x,y)) 1 with h'|h'
      · nlinarith [h1 y hy,show 0 < C*(M+1) by positivity]
      have hu := (self_le_rpow_of_one_le h' B.one_lt.le).trans huv
      linarith [h1 y hy]
    have hinv : (d.V (t,x,y))⁻¹ ≤ (1+C*(M+1))*P.R (t,y)*L := by
      refine le_trans (le_of_eq ?_) (mul_le_mul hq (hl t ht x).2 (inv_pos.mpr ha).le
        ((div_pos ha hv').le.trans hq))
      field_simp
    have hvv : d.V (t,x,y) ≤ (1+K)*P.R (t,y) := by
      have hs : |d.V (t,x,y)| ^ B.h ≤ K * P.R (t,y) := hk (t,x,y) ⟨ht,hy⟩
      rw [abs_of_pos hv'] at hs
      rcases le_total (d.V (t,x,y)) 1 with h'|h'
      · nlinarith [h1 y hy]
      linarith [(self_le_rpow_of_one_le h' B.one_lt.le).trans hs,h1 y hy]
    unfold Model.fibre G
    linarith only [hvv,hinv]
  have hsum := integral_mono_ae (hv.fun_add hi) (m.integrable_R.const_mul G) he
  rw [integral_add hv hi, integral_const_mul] at hsum
  have hb := LSV.probability_inverse_mean_le _ hv
    (m.supported.mono fun y hy => d.V_pos _ ht x y hy) hi
  let z := d.mean t x m.law
  have hz : z + z⁻¹ ≤ G * ∫ y, P.R (m.t,y) ∂m.law :=
    (add_le_add_right hb _).trans hsum
  have hsq : log z ^ 2 ≤ 4*(z+z⁻¹) := by
    rcases le_total 1 z with h'|h'
    · linarith [log_sq_aux h',inv_pos.mpr hp]
    have hi' := log_sq_aux (one_le_inv₀ hp |>.mpr h')
    rw [Real.log_inv,neg_sq] at hi'
    change 0 < z at hp
    change log z ^ 2 ≤ 4 * z⁻¹ at hi'
    linarith
  have hR := integral_mono_ae (integrable_const _) m.integrable_R
    (m.supported.mono fun y hy => h1 y hy)
  rw [integral_const,probReal_univ,one_smul] at hR
  apply (power_le_one_add_sq hr.1 hr.2.1 (log z)).trans
  linarith only [hsq,hz,hR]

end
end LSV.Interval
