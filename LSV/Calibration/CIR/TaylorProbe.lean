/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorInterior
import LSV.Calibration.V5.DiracScore

/-!
# Testing a transition against the normalized price flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

variable (H : Elliptic f T) {e : ℝ}

open V5 (start Transitions band slab slab_inner slab_time rate scoreCost measurable_scoreCost bell tail_exponent start_measurable)


def test (a : Field) (k : ℝ → ℝ) (c : ℝ) (w : Pt) (y : ℝ) :=
  (deriv k (w.2-y)*a (w.1,y)+k (w.2-y)*a (w.1,y))/2/c

def sample (H : Elliptic f T) (k : ℝ → ℝ) (c x : ℝ) (w : Pt) :=
  ∫ y, start f x (w.1,y) * test H.coeff k c w y

theorem test_meas (hc : ContDiff ℝ ∞ k) (c : ℝ) :
    Measurable (Function.uncurry (test H.coeff k c)) := by
  have ha : Measurable (fun z : Pt × ℝ => H.coeff (z.1.1,z.2)) := H.coeff_bdd.meas.comp (measurable_fst.fst.prodMk measurable_snd)
  have hd := (contDiff_infty_iff_deriv.mp hc).2.continuous.measurable
  have hh : Measurable (fun z : Pt × ℝ => z.1.2-z.2) := measurable_fst.snd.sub measurable_snd
  exact ((((hd.comp hh).mul ha).add ((hc.continuous.measurable.comp hh).mul ha)).div_const _).div_const _

theorem sample_meas (hc : ContDiff ℝ ∞ k) (c : ℝ) :
    Measurable (fun u : ℝ × Pt => sample H k c u.1 u.2) := by
  have hm : Measurable (fun u : (ℝ × Pt) × ℝ =>
      start f u.1.1 (u.1.2.1,u.2) * test H.coeff k c u.1.2 u.2) :=
    ((start_measurable H.measurable).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
      ((test_meas H hc c).comp (measurable_fst.snd.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem flux_eq (Q : ℝ → ProbabilityMeasure ℝ) (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (c : ℝ) (w : Pt) :
    flux Q H.coeff k c w = ∫ y, test H.coeff k c w y ∂(Q w.1 : Measure ℝ) := by
  have hi {l : ℝ → ℝ} (hl : Continuous l) (hk' : HasCompactSupport l) :
      Integrable (fun y => l (w.2-y) * H.coeff (w.1,y)) (Q w.1 : Measure ℝ) := by
    obtain ⟨M,_,hm⟩ := H.coeff_bdd.bound
    exact scalarMeasureConvolution_slice_integrable (Q w.1) l (fun y => H.coeff (w.1,y)) hl hk'
      (H.coeff_bdd.meas.comp (measurable_const.prodMk measurable_id)) M (fun _ => hm _) w.2
  unfold flux weighted averageLaw scalarMeasureConvolution test
  rw [integral_div,integral_div,integral_add (hi (contDiff_infty_iff_deriv.mp hc).2.continuous hk.deriv)
    (hi hc.continuous hk)]

theorem test_bound (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (c : ℝ) (w : Pt) :
    ∃ B, ∀ y, ‖test H.coeff k c w y‖ ≤ B := by
  obtain ⟨M,_,hm⟩ := H.coeff_bdd.bound
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuous hc.continuous
  obtain ⟨D,hd⟩ := hk.deriv.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp hc).2.continuous
  refine ⟨(D*M+B*M)/‖(2:ℝ)‖/‖c‖,fun y => ?_⟩
  unfold test
  rw [norm_div,norm_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans ?_) (norm_nonneg _)) (norm_nonneg _)
  rw [norm_mul,norm_mul,Real.norm_eq_abs (H.coeff _)]
  exact add_le_add (mul_le_mul (hd _) (hm _) (abs_nonneg _) ((norm_nonneg _).trans (hd 0)))
    (mul_le_mul (hb _) (hm _) (abs_nonneg _) ((norm_nonneg _).trans (hb 0)))

end Morrey

end
end LSV.Calibration.CIR
