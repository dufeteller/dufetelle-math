/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RemoveDensity

/-!
# Quantitative conditional price translations inside a positive time strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

def shift (n : ℕ) (d : ℝ) (z : D.Time × ℝ) :=
  (F.A n).shiftDistance (D.temp F.m z.1) (F.dual n z.1) d z.2

theorem shift_measurable (n : ℕ) (d : ℝ) : Measurable (F.shift n d) := by
  let f (z : (D.Time × ℝ) × ℝ) :=
    ((F.A n).slice (F.input n z.1.1 z.1.2)).u z.2
  have hm : Measurable f := by
    have hh := (F.A n).u_measurable.comp (((F.input_continuous n).measurable.comp measurable_fst).prodMk
      measurable_snd)
    simp only [Function.comp_def] at hh
    unfold f
    exact hh
  have he := continuous_abs.measurable.comp (hm.sub (hm.comp
    (((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add_const d)).prodMk measurable_snd)))
  have hi := (he.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable
  simp only [Function.comp_def,Pi.sub_apply,f,input] at hi
  unfold shift Stage.shiftDistance Slice.distance
  exact hi

def window (n : ℕ) (R d : ℝ) :=
  (F.J n).extend (fun t => ∫ x in Ioc (-R) R, F.shift n d (t,x))

theorem window_measurable (n : ℕ) (R d : ℝ) : Measurable (F.window n R d) :=
  ((F.shift_measurable n d).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (-R) R))).measurable.dite measurable_const measurableSet_Ioc

theorem window_eq (n : ℕ) (R d : ℝ) (t : D.Time) : F.window n R d t =
    ∫ x in Ioc (-R) R, F.shift n d (t,x) := by
  unfold window Scheme.extend
  rw [dite_eq_left (show t.val ∈ Ioc 0 (F.J n).D.T from t.2)]
  rfl

theorem window_nonneg (n : ℕ) (R d s : ℝ) : 0 ≤ F.window n R d s := by
  unfold window Scheme.extend
  split
  · exact integral_nonneg (fun _ => Slice.distance_nonneg _ _)
  · exact le_rfl

theorem window_bound (q : LSV.Interval.PriceDensity D.T F.Z.Q) (n : ℕ) (t : D.Time)
    {R c r L d : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hq : ∀ x ∈ Icc (-(R+1)) (R+1), c ≤ q.q (t,x))
    (hr : 0 < r) (hL : 0 < L) (hd : d ∈ Icc 0 1) :
    F.window n R d t ≤
      2*((2*r^F.α*F.energyOn n t + 2/L*F.K)/c) +
        4*L/r*(d*(2*R+(F.energyOn n t/c)/(4*F.U.mode.w r))) := by
  have hu (x : ℝ) (hx : x ∈ Ioc (-R) (R+1)) : c ≤ q.q (t,x) :=
    hq x ⟨by linarith [hx.1],hx.2⟩
  obtain ⟨hi,hb⟩ := F.window_X q n t hc hu measurableSet_Ioc
  obtain ⟨hj,hk⟩ := F.window_tail q n t hc hu measurableSet_Ioc hr hL
  rw [F.window_eq]
  refine ((F.A n).local_translation (D.temp F.m t) (F.dual n t) hr hL
    (by linarith : -R ≤ R) hd hi hj).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hk two_pos.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (by linarith) (div_le_div_of_nonneg_right hb
        (mul_nonneg (by norm_num) (F.U.mode.bounds hr).1.le))) hd.1)
      (by positivity))

end Sequence

end
end LSV.Calibration.CIR
