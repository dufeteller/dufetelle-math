/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ParabolicScaling

/-!
# A dyadic descent on parabolic rectangles
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


theorem positive_half {F : ℝ → ℝ} (hc : Continuous F)
    {t L : ℝ} (hl : 0 < L) (hp : 0 < ∫ s in Icc (t-L) t, F s) :
    ∃ u : ℝ, Icc (u-L/2) u ⊆ Icc (t-L) t ∧ 0 < ∫ s in Icc (u-L/2) u, F s := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (t-L) (t-L/2) (μ := volume)) (hc.intervalIntegrable _ t)
  rw [intervalIntegral.integral_of_le (by linarith : t-L ≤ t-L/2),
    intervalIntegral.integral_of_le (by linarith : t-L/2 ≤ t),
    intervalIntegral.integral_of_le (by linarith : t-L ≤ t),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at he
  by_cases h : 0 < ∫ s in Icc (t-L/2) t, F s
  · exact ⟨t,Icc_subset_Icc_left (by linarith),h⟩
  refine ⟨t-L/2,?_,?_⟩
  · exact Icc_subset_Icc (by linarith) (by linarith)
  rw [show t-L/2-L/2 = t-L by ring]
  linarith

theorem section_cont {F : Field} (hc : Continuous F) {x y : ℝ} (h : x ≤ y) :
    Continuous (fun t => ∫ s in Icc x y, F (t,s)) := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => F (t,s)) hc x y

theorem positive_child {F : Field} (hc : Continuous F) {z : Pt} {r : ℝ}
    (hr : 0 < r) (hp : 0 < ∫ w in rect z r, F w) :
    ∃ y : Pt, rect y (r/2) ⊆ rect z r ∧ 0 < ∫ w in rect y (r/2), F w := by
  have hi : IntegrableOn F (rect z r) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (rect_compact z r)
  erw [setIntegral_prod F hi] at hp
  have h := section_cont hc (by linarith : z.2-r ≤ z.2+r)
  obtain ⟨u,hu,hu'⟩ := positive_half h (sq_pos_of_pos hr) hp
  obtain ⟨v,hv,hv'⟩ := positive_half h (by positivity : 0 < r^2/2) hu'
  rw [show r^2/2/2 = (r/2)^2 by ring] at hv hv'
  let I := Icc (v-(r/2)^2) v
  let J := Icc (z.2-r) (z.2+r)
  have he : IntegrableOn F (I ×ˢ J) (volume.prod volume) :=
    hi.mono_set (Set.prod_mono (hv.trans hu) Subset.rfl)
  rw [IntegrableOn,← Measure.prod_restrict] at he
  change 0 < ∫ t in I, ∫ x in J, F (t,x) at hv'
  rw [← integral_prod F he,integral_prod_symm F he] at hv'
  have hc' := section_cont (hc.comp continuous_swap) (sub_le_self v (sq_nonneg (r/2)))
  have hh : 0 < ∫ x in Icc (z.2+r-2*r) (z.2+r), ∫ t in I, F (t,x) := by
    rw [show z.2+r-2*r = z.2-r by ring]
    exact hv'
  obtain ⟨x,hx,hx'⟩ := positive_half hc' (by positivity : 0 < 2*r) hh
  rw [show z.2+r-2*r = z.2-r by ring] at hx
  let y : Pt := (v,x-r/2)
  have hy : Icc (y.2-r/2) (y.2+r/2) = Icc (x-2*r/2) x := by
    simp only [y]
    congr 1 <;> ring
  have hs : rect y (r/2) ⊆ rect z r := Set.prod_mono (hv.trans hu) (by rw [hy]; exact hx)
  refine ⟨y,hs,?_⟩
  have hg : IntegrableOn F (rect y (r/2)) (volume.prod volume) := hi.mono_set hs
  rw [IntegrableOn,rect,← Measure.prod_restrict] at hg
  change 0 < ∫ w in rect y (r/2), F w ∂(volume.prod volume)
  rw [rect,← Measure.prod_restrict,integral_prod_symm _ hg,hy]
  exact hx'

end
end LSV.Calibration.V5.Parabolic
