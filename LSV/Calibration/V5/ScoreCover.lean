/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Multiscale

/-!
# Summing local divergence estimates without losing the tails

This is the compensation step of Section 3.3. The PDE input is the
unweighted local bound for the gradient g on each small box. There is
no hypothesis about an inverse moment or a derivative of the kernel.
-/

open MeasureTheory Set Real
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

/-- Heights of enlarged boxes in rescaled variables. -/
def height (v : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) := sSup ((fun w => v w.1 w.2) '' U)

theorem tail_exponent {j θ : ℝ} (hj : 1 < j) (ht : 1-1/j < θ) :
    0 < j-(j-1)/θ := by
  have hp := zero_lt_one.trans hj
  have hθ : 0 < θ := lt_trans (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))) ht
  rw [sub_pos,div_lt_iff₀ hθ]
  have h := mul_lt_mul_of_pos_left ht hp
  rw [mul_sub,mul_one,mul_one_div_cancel hp.ne'] at h
  exact h

theorem score_compensation {j θ b L u : ℝ} (hj : 1 < j) (ht : 0 < θ)
    (hb : 0 < b) (hL : 0 < L) (hu : 0 < u) (h : b ≤ L * u^θ) (g : ℝ) :
    |g|^j / u^(j-1) ≤ (L/b)^((j-1)/θ) * |g|^j := by
  let k := (j-1)/θ
  have h₀ : 0 < k := div_pos (sub_pos.mpr hj) ht
  have h₁ : b/L ≤ u^θ := (div_le_iff₀ hL).mpr (by rwa [mul_comm])
  have h₂ := rpow_le_rpow (by positivity) h₁ h₀.le
  rw [← rpow_mul hu.le,show θ*k = j-1 from mul_div_cancel₀ _ ht.ne'] at h₂
  rw [div_eq_inv_mul,show L/b = (b/L)⁻¹ by rw [inv_div],inv_rpow (by positivity)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) h₂ |>
    fun h => by simpa only [one_div] using h) (by positivity)

/-- The constant is uniform over all rescaled kernels and countable
covers at this resolution. The right side is finite for Gaussian heights. -/
theorem score_cover {c C B j θ : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 < B)
    (hj : 1 < j) (ht : 1-1/j < θ) (ht' : θ < 1) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ v K, GaussianFlow v K c C B →
      ∀ (g : ℝ × ℝ → ℝ), Measurable g →
      ∀ (ι : Type) [Countable ι] (Q U : ι → Set (ℝ × ℝ)),
      Icc (1:ℝ) 2 ×ˢ (univ : Set ℝ) ⊆ ⋃ i, Q i →
      (∀ i, (U i).Nonempty) →
      (∀ i, ∀ z ∈ U i, z.1 ∈ Icc (3/4:ℝ) (9/4)) →
      (∀ i, ∀ w ∈ Q i, w.1 ∈ Icc (3/4:ℝ) (9/4) ∧
        ∀ z ∈ U i, |w.1-z.1| ≤ ε^2 ∧ |w.2-z.2| ≤ ε) →
      ∀ D : ℝ, 0 ≤ D →
      (∀ i, (∫⁻ w in Q i, ENNReal.ofReal (|g w|^j)) ≤ ENNReal.ofReal (D*(height v (U i))^j)) →
      (∫⁻ w in Icc (1:ℝ) 2 ×ˢ (univ : Set ℝ),
        ENNReal.ofReal (|g w|^j / (v w.1 w.2)^(j-1))) ≤
        ENNReal.ofReal (D*L^((j-1)/θ)) *
          ∑' i, ENNReal.ofReal ((height v (U i))^(j-(j-1)/θ)) := by
  have hp := zero_lt_one.trans hj
  have hθ : 0 < θ := lt_trans (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))) ht
  obtain ⟨ε,L,hε,hL,h⟩ := multiscale_comparison hc hC hB hθ ht'
  refine ⟨ε,L,hε,hL,?_⟩
  intro v K H g hg ι _ Q U hcover hn htU hQ D hD hgrad
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le Q _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  let b := height v (U i)
  have hi {s : ℝ} (hs : s ∈ Icc (3/4:ℝ) (9/4)) : s ∈ Icc (1/4:ℝ) 3 :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hb : 0 < b := by
    obtain ⟨z,hz⟩ := hn i
    refine (H.values _ (hi (htU i z hz)) z.2).1.trans_le (le_csSup ?_ ⟨z,hz,rfl⟩)
    exact ⟨B,by rintro _ ⟨s,hs,rfl⟩; exact (H.values _ (hi (htU i s hs)) s.2).2⟩
  let k := (j-1)/θ
  have hh : ∀ w ∈ Q i, |g w|^j / v w.1 w.2 ^ (j-1) ≤ (L/b)^k * |g w|^j := by
    intro w hw
    obtain ⟨hs,hz⟩ := hQ i w hw
    apply score_compensation hj hθ hb hL (H.values _ (hi hs) _).1
    apply csSup_le ((hn i).image _)
    rintro _ ⟨z,hzu,rfl⟩
    exact h v K H _ hs _ (htU i z hzu) _ _ (hz z hzu).1 (hz z hzu).2
  have hm : Measurable (fun w => ENNReal.ofReal (|g w|^j)) := by fun_prop
  refine le_trans (b := ∫⁻ w in Q i, ENNReal.ofReal ((L/b)^k) * ENNReal.ofReal (|g w|^j)) ?_ ?_
  · refine setLIntegral_mono (measurable_const.mul hm) (fun w hw => ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hh w hw)
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right (hgrad i) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal ((L/b)^k * (D*b^j)) = ENNReal.ofReal (D*L^k*b^(j-k))
  rw [Real.div_rpow hL.le hb.le,Real.rpow_sub hb]
  congr 1
  ring

end
end LSV.Calibration.V5
