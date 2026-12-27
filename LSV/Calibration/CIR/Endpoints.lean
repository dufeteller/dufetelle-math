/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Quadratic

/-!
# Integration by parts on the positive half-line without trace data
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

variable {u G : ℝ → ℝ} {a b : ℝ}

private theorem small_point (hu : Integrable u ray) {J : Set ℝ} (hj : MeasurableSet J)
    (hs : J ⊆ Ioi 0) (hd : ¬ IntegrableOn (fun x => x^(-1:ℝ)) J)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ J, |x * u x| < ε := by
  by_contra! h
  apply hd
  refine ((IntegrableOn.mono_set hu hs).abs.div_const ε).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem hj] with x hx
  have hp : 0 < x := hs hx
  have he := h x hx
  rw [abs_mul,abs_of_pos hp] at he
  rw [Real.norm_eq_abs,Real.rpow_neg_one,abs_of_pos (inv_pos.mpr hp)]
  change x⁻¹ ≤ |u x|/ε
  rw [inv_le_iff_one_le_mul₀ hp,mul_comm _ x,← mul_div_assoc,le_div_iff₀ hε,one_mul]
  exact he

theorem near_zero (hu : Integrable u ray) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Ioo (0:ℝ) a, |x * u x| < ε :=
  small_point hu measurableSet_Ioo (fun _ hx => hx.1)
    (by rw [intervalIntegral.integrableOn_Ioo_rpow_iff ha]; simp) hε

/-- It suffices to control the increments of the primitive across
arbitrarily large compact intervals. The boundary values are selected
using the divergence of dy/y at both ends. -/
theorem integral_zero (hu : Integrable u ray) (hg : Integrable G ray)
    (hb : ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Ioo (0:ℝ) R, ∀ b > 2*R, a < b →
      |∫ y in Ioc a b, G y| ≤ |a*u a| + |b*u b|) :
    (∫ y, G y ∂ray) = 0 := by
  obtain ⟨R,hR,h⟩ := hb
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have he' : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha ea using fun n => small_point hu (J := Ioo 0 (min R (e n))) measurableSet_Ioo
    (fun _ hx => hx.1) (by rw [intervalIntegral.integrableOn_Ioo_rpow_iff (lt_min hR (he n))]; simp) (he n)
  choose b hb eb using fun n : ℕ => small_point hu (J := Ioi (max (2*R) (n:ℝ))) measurableSet_Ioi
    (Ioi_subset_Ioi ((show 0 ≤ 2*R by positivity).trans (le_max_left ..)))
    (by rw [integrableOn_Ioi_rpow_iff ((show 0 < 2*R by positivity).trans_le (le_max_left ..))]; simp) (he n)
  have hlim : Tendsto (fun n => ∫ y, (Ioc (a n) (b n)).indicator G y ∂ray)
      atTop (𝓝 (∫ y, G y ∂ray)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖G y‖)
      (fun _ => (hg.indicator measurableSet_Ioc).aestronglyMeasurable) hg.norm
      (fun n => ae_of_all _ fun y => norm_indicator_le_norm_self ..) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he'.eventually (gt_mem_nhds (show 0 < y from hy)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n hn hm
    exact (indicator_of_mem (show y ∈ Ioc (a n) (b n) from
      ⟨(lt_min_iff.mp (ha n).2).2.trans hn,hm.trans ((le_max_right ..).trans (le_of_lt (hb n)))⟩) G).symm
  apply tendsto_nhds_unique hlim
  have hl := he'.add he'
  rw [add_zero] at hl
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (show Ioc (a n) (b n) ⊆ Ioi 0 from fun _ hx =>
      (ha n).1.trans hx.1)]
  have he₁ := (lt_min_iff.mp (ha n).2).1
  have he₂ := (max_lt_iff.mp (show max (2*R) (n:ℝ) < b n from hb n)).1
  exact (h _ ⟨(ha n).1,he₁⟩ _ he₂ (by linarith)).trans (add_le_add (ea n).le (eb n).le)

theorem increment {F : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ y ∂ray, HasDerivAt F (G y) y) :
    (∫ y in Ioc a b, G y) = F b - F a := by
  have hs : Ioc a b ⊆ Ioi 0 := fun _ h => ha.trans h.1
  rw [← hc.integral_deriv_eq_sub,intervalIntegral.integral_of_le hab]
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs hd).mono
    fun _ hy => hy.deriv.symm)


end
end LSV.Calibration.CIR
