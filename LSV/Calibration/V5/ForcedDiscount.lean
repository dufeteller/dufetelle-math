/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GalerkinExistence
import LSV.Interval.Discount

/-!
# An integrable source in the discounted energy inequality

Adding the remaining source integral removes it from the derivative.
Integrability of the nonnegative dissipation follows from the estimate.
-/

open MeasureTheory Set Real
open LSV.Interval (primitive_increment integral_balance_regular discounted_bound)
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.V5

theorem forced_discount {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hk : 0 ≤ k)
    {F f g r : ℝ → ℝ} (hi : IntegrableOn f (Icc a b))
    (he : ∀ s ∈ Icc a b, F s - F a = ∫ u in Ioc a s, f u)
    (hp : ∀ s ∈ Icc a b, 0 ≤ F s)
    (hr : IntegrableOn r (Icc a b)) (hr' : ∀ s, 0 ≤ r s)
    (mg : Measurable g) (hg : ∀ s, 0 ≤ g s)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), f s + g s ≤ k * F s + r s) :
    IntegrableOn g (Icc a b) ∧
    F b + (∫ s in Ioc a b, g s) ≤ exp (k*b) * (F a + ∫ s in Ioc a b, r s) := by
  let G (s : ℝ) := F s + ∫ u in Ioc s b, r u
  have hG (s : ℝ) : F s ≤ G s :=
    le_add_of_nonneg_right (integral_nonneg hr')
  have he' (s : ℝ) (hs : s ∈ Icc a b) :
      G s - G a = ∫ u in Ioc a s, f u - r u := by
    have hu : Ioc a s ⊆ Icc a b := fun _ h => ⟨h.1.le,h.2.trans hs.2⟩
    rw [integral_sub (hi.mono_set hu) (hr.mono_set hu),← he _ hs]
    unfold G
    rw [← primitive_increment hr hs (right_mem_Icc.mpr hab) hs.2]
    ring
  obtain ⟨hc,hd⟩ := integral_balance_regular hab (F := G) (g := fun s => f s - r s)
    (hi.sub hr) he'
  have hb : ∀ᵐ s ∂volume.restrict (Icc a b), f s - r s + g s ≤ k * G s := by
    filter_upwards [h] with s hs
    linarith only [hs,mul_le_mul_of_nonneg_left (hG s) hk]
  have hGi : IntegrableOn G (Icc a b) := by
    have ht := hc.continuousOn
    rw [uIcc_of_le hab] at ht
    exact ht.integrableOn_Icc
  have hgi : IntegrableOn g (Icc a b) := by
    refine ((hGi.const_mul k).sub (hi.sub hr)).mono' mg.aestronglyMeasurable ?_
    filter_upwards [hb] with s hs
    simp only [Pi.sub_apply,Real.norm_of_nonneg (hg s)]
    linarith
  have hu := discounted_bound ha hab hk hc hd (fun s hs => (hp s hs).trans (hG s)) hgi
    (ae_of_all _ hg) hb b (right_mem_Icc.mpr hab)
  exact ⟨hgi,(add_le_add_left (hG b) _).trans hu⟩

end LSV.Calibration.V5
