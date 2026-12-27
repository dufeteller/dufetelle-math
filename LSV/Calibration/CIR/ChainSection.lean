/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainAnchor
import LSV.Calibration.CIR.DynamicGradient

/-!
# Canonical measurable representatives of the logarithmic sections
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}


open LSV.Interval (SectionDerivative)
open V5.Parabolic (Field)

def logRep (F G : Field) (z : ℝ × ℝ) :=
  Line.rep (fun x => log (F (z.1,x))) (row G z.1) z.2

theorem logRep_meas {F G : Field} (hf : Measurable F) (hg : Measurable G) :
    Measurable (logRep F G) := Line.rep_measurable hf.log hg

structure LogLine (u f g : ℝ → ℝ) : Prop where
  eq : ∀ᵐ x, exp (u x) = f x
  cont : Continuous u
  ac : ∀ a b, AbsolutelyContinuousOnInterval u a b
  diff : ∀ᵐ x, HasDerivAt u (g x) x

theorem log_section {F G : Field} (hf : ∀ᵐ x, 0 < F (t,x))
    (h : SectionDerivative univ (fun x => log (F (t,x))) (row G t)) :
    LogLine (row (logRep F G) t) (row F t) (row G t) := by
  obtain ⟨w,he,hc,ha,hd⟩ := h.line
  have hw (x : ℝ) : (∫ y in (1:ℝ)..x, row G t y) = w x - w 1 := by
    rw [← (ha 1 x).integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (hd.mono fun y hy _ => hy.deriv.symm)
  have hr : row (logRep F G) t = w := by
    have hk : Line.constant (fun x => log (F (t,x))) (row G t) = w 1 := by
      refine (integral_congr_ae (g := fun _ => w 1) ?_).trans ?_
      · filter_upwards [ae_restrict_of_ae he] with x hx
        rw [hw,← hx]
        ring
      norm_num [integral_const,Measure.real,Real.volume_Icc]
    funext x
    unfold row logRep
    rw [Line.rep,hk,hw]
    ring
  rw [hr]
  refine ⟨?_,hc,ha,hd⟩
  filter_upwards [he,hf] with x hx hp
  rw [hx,exp_log hp]
  rfl

theorem LogLine.ac_exp (H : LogLine u f g) (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => exp (u x*c)) a b := by
  have ha := H.ac a b
  obtain ⟨K,hK⟩ := ha.exists_bound
  have hd : ContDiff ℝ 1 (fun x => exp (x*c)) := by fun_prop
  obtain ⟨M,hM⟩ := hd.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-K) K) isCompact_Icc
  exact hM.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.mp (hK x hx)) ha

theorem LogLine.bounds (H : LogLine u f g) (hab : a ≤ b) (he : ∀ᵐ x, f x ∈ Icc a b)
    (x : ℝ) : exp (u x) ∈ Icc a b := by
  have hh : (fun y => min b (max a (exp (u y)))) = (fun y => exp (u y)) := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_
      (continuous_const.min (continuous_const.max (continuous_exp.comp H.cont))) (continuous_exp.comp H.cont)
    filter_upwards [H.eq,he] with y hy hy'
    rw [hy,max_eq_right hy'.1,min_eq_right hy'.2]
  change (fun y => exp (u y)) x ∈ _
  rw [← hh]
  exact ⟨le_min hab (le_max_left ..),min_le_left ..⟩


end Chain

end
end LSV.Calibration.CIR
