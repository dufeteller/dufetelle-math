/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.LogValue

/-!
# Jensen bounds in the two fibre laws
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

theorem Fibre.tilted_square (m : Fibre P) {x : ℝ} (h : B.Good m.t x)
    (hs : B.OnSection m.t x m.law) :
    (∫ y, d.weight m.t x m.law y * D.l (m.t,x,y) ∂m.law)^2 ≤
      2 * B.C * (∫ y, P.R (m.t,y) ∂m.law) := by
  let w := d.weight m.t x m.law
  let l (y : ℝ) := D.l (m.t,x,y)
  let c := ∫ y, w y * l y ∂m.law
  obtain ⟨hi,hb⟩ := B.tilted_derivative m.ht x m.supported m.integrable_R hs
  have hw := m.weight_slow B x
  have hj := m.integrable_slow (hw.mul (h.growth m.ht).2.2.1)
  have hk := m.integrable_slow hw
  obtain ⟨_,hp,hu⟩ := m.calibrated B x
  have hh : ∀ᵐ y ∂m.law, 2*c*(w y*l y) - c^2*w y ≤ w y*l y^2 := by
    filter_upwards [m.supported] with y hy
    have hw' : 0 ≤ w y := (div_pos (d.V_pos _ m.ht x y hy) hp).le
    linarith only [mul_nonneg hw' (sq_nonneg (l y-c))]
  have he := (integral_mono_ae ((hj.const_mul (2*c)).sub (hk.const_mul (c^2))) hi hh).trans hb
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hj.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul,hu] at he
  change 2*c*c - c^2*1 ≤ _ at he
  change c^2 ≤ _
  linarith only [he]

private theorem power_add (hr : 1 < r) (s u : ℝ) :
    |s + u|^r ≤ 2^(r-1) * (|s|^r + |u|^r) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le s u) (zero_le_one.trans hr.le)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨|s|,abs_nonneg _⟩ : NNReal) (⟨|u|,abs_nonneg _⟩ : NNReal) hr.le

theorem Family.shift_jensen (F : Family P ι) (φ : ι → PlaneTest d)
    (v : ι → ℝ) (x : ℝ) (hr : 1 < r)
    (hi : Integrable (F.plane_tiltedPowers φ v r x) (F.fibre v x).law) :
    |F.t * F.plane_shift φ v x|^r ≤
      ∫ y, F.plane_tiltedPowers φ v r x y ∂(F.fibre v x).law := by
  let m := F.fibre v x
  let g (y : ℝ) := F.t * F.plane_priceScore φ v x y
  have hg : Integrable g m.law :=
    (m.integrable_slow (F.plane_priceScore_slow φ v x)).const_mul _
  have he : ∀ᵐ y ∂m.law, |g y|^r ≤ F.plane_tiltedPowers φ v r x y :=
    ae_of_all _ fun _ => le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hk : Integrable (fun y => |g y|^r) m.law := by
    refine hi.mono' (((F.plane_priceScore_slow φ v x).measurable.const_mul F.t).norm.pow_const r).aestronglyMeasurable ?_
    exact he.mono fun y hy => (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).trans_le hy
  have hj := LSV.probability_mean_power_le (fun y => |g y|) r hr.le
    (ae_of_all _ fun _ => abs_nonneg _) hg.abs hk
  have hu := norm_integral_le_integral_norm (μ := m.law) g
  simp only [Real.norm_eq_abs] at hu
  have h := (Real.rpow_le_rpow (abs_nonneg _) hu (zero_le_one.trans hr.le)).trans
    (hj.trans (integral_mono_ae hk hi he))
  have hid : (∫ y, g y ∂m.law) = -(F.t * F.plane_shift φ v x) := by
    unfold g m
    rw [integral_const_mul,F.plane_score_mean,mul_neg]
  rwa [hid,abs_neg] at h

theorem Bounds.log_powers (H : Target d) (hr : B.Allows r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (F : Family P ι) (φ : ι → PlaneTest d)
      (v : ι → ℝ) (x : ℝ), δ ≤ F.t → B.Good F.t x →
      B.OnSection F.t x (F.fibre v x).law →
      |F.logMean v x|^r + |F.logSlope φ v D x|^r ≤
      C * (F.t^2*(∫ y, F.plane_dissipation φ v x y ∂(F.fibre v x).law)) +
      K*(∫ y, P.R (F.t,y) ∂(F.fibre v x).law) := by
  obtain ⟨C,K,hC,hK,h⟩ := Bounds.plane_tilted_powers H hr
  obtain ⟨N,hN,hn⟩ := B.fibre_log_bound hr
  have hc := B.positive
  let a := (2:ℝ)^(r-1)
  let b := (δ^r)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a*b*C,N+a*(1+2*B.C+b*K),by positivity,by positivity,?_⟩
  intro ι _ F φ v x ht hx hs
  let m := F.fibre v x
  let R := ∫ y, P.R (F.t,y) ∂m.law
  let c := ∫ y, d.weight F.t x m.law y * D.l (F.t,x,y) ∂m.law
  let s := F.plane_shift φ v x
  let G := ∫ y, F.plane_dissipation φ v x y ∂m.law
  have hR : 1 ≤ R := by
    have he := integral_mono_ae (integrable_const _) m.integrable_R
      (m.supported.mono fun y hy => (P.one_le F.ht hy).trans (P.upper _ F.ht y hy))
    rwa [integral_const,probReal_univ,one_smul] at he
  have hc' : |c|^r ≤ (1+2*B.C)*R := by
    have hu : c^2 ≤ 2*B.C*R := m.tilted_square hx hs
    linarith only [power_le_one_add_sq hr.1 hr.2.1 c,hu,hR]
  have hs' : |s|^r ≤ b*(C*F.t^2*G + K*R) := by
    obtain ⟨hi,hb'⟩ := h ι F φ v x
    have he : |F.t*s|^r ≤ C*F.t^2*G + K*R := (F.shift_jensen φ v x hr.1 hi).trans hb'
    rw [abs_mul,abs_of_pos (hδ.trans_le ht),Real.mul_rpow (hδ.trans_le ht).le (abs_nonneg _)] at he
    apply (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hδ r)).mpr
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ.le ht (zero_le_one.trans hr.1.le))
      (Real.rpow_nonneg (abs_nonneg _) _)).trans he
  rw [F.logSlope_eq φ v hx]
  have hh : |F.logMean v x|^r ≤ N*R := hn m x
  apply (add_le_add hh ((power_add hr.1 c s).trans
    (mul_le_mul_of_nonneg_left (add_le_add hc' hs') ha.le))).trans
  unfold R G m
  exact le_of_eq (by ring)

end
end LSV.Interval
