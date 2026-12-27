/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTail

/-!
# Recovering an Lp norm by integrating quadratic level sets
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}
variable {γ a : ℝ} {S : Set Pt}

def layers (S : Set Pt) (f : Field) (γ a t : ℝ) :=
  ∫⁻ z in S, ENNReal.ofReal (tail f (a*t^γ⁻¹) z)

theorem joint_tail (hf : Bdd f) (γ a : ℝ) :
    Measurable (fun w : ℝ × Pt => ENNReal.ofReal (tail f (a*w.1^γ⁻¹) w.2)) := by
  have hm : Measurable (fun w : ℝ × Pt => f w.2^2) := hf.sq.meas.comp measurable_snd
  exact (hm.ite (measurableSet_lt (measurable_const.mul
    (measurable_fst.pow_const _)) hm) measurable_const).ennreal_ofReal

theorem layer_meas (hf : Bdd f) (S : Set Pt) (γ a : ℝ) : Measurable (layers S f γ a) :=
  (joint_tail hf γ a).lintegral_prod_right'

theorem layers_total (hf : Bdd f) (hs : IsCompact S) (γ a t : ℝ) :
    layers S f γ a t = ENNReal.ofReal (total S f (a*t^γ⁻¹)) :=
  (ofReal_integral_eq_lintegral_ofReal (on_compact (tail_bdd hf _) hs)
    (ae_of_all _ fun _ => (tail_range ..).1)).symm

theorem layer_point (f : Field) (z : Pt) (hg : 0 < γ) (ha : 0 < a) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (tail f (a*t^γ⁻¹) z)) =
      ENNReal.ofReal (|f z|^(2+2*γ) / a^γ) := by
  let s := Ioo 0 ((f z^2/a)^γ)
  have he : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (tail f (a*t^γ⁻¹) z)) =
      ∫⁻ t in Ioi (0:ℝ), s.indicator (fun _ => ENNReal.ofReal (f z^2)) t := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hu : t ∈ s ↔ a*t^γ⁻¹ < f z^2 := by
      rw [mul_comm,← lt_div_iff₀ ha,← rpow_lt_rpow_iff (by positivity) (by positivity) hg,
        rpow_inv_rpow ht'.le hg.ne']
      exact and_iff_right ht'
    simp only [Set.indicator,hu,tail]
    split <;> simp
  rw [he,lintegral_indicator (show MeasurableSet s from measurableSet_Ioo),
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self,
    setLIntegral_const,Real.volume_Ioo,sub_zero,← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [div_rpow (sq_nonneg _) ha.le,← mul_div_assoc]
  have hx : |f z|^(2+2*γ) = f z^2*(f z^2)^γ := by
    have hh : |f z|^(2:ℝ) = f z^2 := by rw [Real.rpow_two,sq_abs]
    rw [rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by positivity),
      Real.rpow_mul (abs_nonneg _) 2 γ,hh]
  rw [hx]

theorem layer_norm (hf : Bdd f) (hs : IsCompact S) (hg : 0 < γ) (ha : 0 < a) :
    (∫⁻ t in Ioi (0:ℝ), layers S f γ a t) =
      ENNReal.ofReal ((∫ w in S, |f w|^(2+2*γ)) / a^γ) := by
  let F (t : ℝ) (z : Pt) := ENNReal.ofReal (tail f (a*t^γ⁻¹) z)
  unfold layers
  rw [lintegral_lintegral_swap (f := F) (joint_tail hf γ a).aemeasurable,
    ← integral_div,ofReal_integral_eq_lintegral_ofReal
      ((on_compact (power_bdd hf (by positivity : 0 ≤ 2+2*γ)) hs).div_const _)
      (ae_of_all _ fun _ => by positivity)]
  exact lintegral_congr fun z => layer_point f z hg ha

end InteriorLp

end
end LSV.Calibration.CIR
