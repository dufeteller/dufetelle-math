/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorLayer
import LSV.Calibration.CIR.InteriorDistribution

/-!
# Integrating the good lambda inequality and absorbing the lower gradient level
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

def moment (S : Set Pt) (f : Field) (p : ℝ) := ∫ z in S, |f z|^p

theorem moment_nonneg (S : Set Pt) (f : Field) (p : ℝ) : 0 ≤ moment S f p :=
  integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _

theorem layer_estimate {δ C : ℝ} (hf : Bdd f) (hg : Bdd g)
    (hγ : 0 < γ) (he : 0 < ε) (hd : 0 < δ) (hc : 0 < C)
    (h : ∀ t > 0, total core g (128*t) ≤
        8*ε*total core g (t/2) + C*total (box 1) f (δ*t)) :
    let X := moment core g (2+2*γ)
    let Y := moment (box 1) f (2+2*γ)
    X / 128^γ ≤ 8*ε*(X / (1/2:ℝ)^γ) + C*(Y / δ^γ) := by
  intro X Y
  have hs : IsCompact core := cylinder_compact _
  have hx : 0 ≤ X := moment_nonneg ..
  have hy : 0 ≤ Y := moment_nonneg ..
  have ht : (∫⁻ s in Ioi (0:ℝ), layers core g γ 128 s) ≤
      ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (8*ε)*layers core g γ (1/2) s +
        ENNReal.ofReal C*layers (box 1) f γ δ s := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h₀
    have hu := rpow_pos_of_pos (show 0 < s from h₀) γ⁻¹
    rw [layers_total hg hs,layers_total hg hs,layers_total hf (box_compact _),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (total_pos ..))
        (mul_nonneg hc.le (total_pos ..)),one_div,inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (h _ hu)
  erw [lintegral_add_left (measurable_const.mul (layer_meas hg core γ (1/2))),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    layer_norm hg hs hγ (by norm_num : (0:ℝ) < 128),
    layer_norm hg hs hγ (by norm_num : (0:ℝ) < 1/2),
    layer_norm hf (box_compact _) hγ hd] at ht
  change ENNReal.ofReal (X/128^γ) ≤ ENNReal.ofReal (8*ε)*ENNReal.ofReal (X/(1/2:ℝ)^γ) +
    ENNReal.ofReal C * ENNReal.ofReal (Y/δ^γ) at ht
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  exact ht

theorem high_power (hm : 0 < m) (M L : ℝ) (hp : 2 < p) :
    ∃ C > 0, ∀ {U : Flow} {A : Field}, Regular m M L U A →
      moment core U.g p ≤ C*moment (box 1) (data U A) p := by
  let γ := (p-2)/2
  have hγ : 0 < γ := by unfold γ; linarith
  let e := min 1 ((1/2:ℝ)^γ/(16*128^γ))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,C,hd,hC,h⟩ := distribution hm M L ⟨he,min_le_left _ _⟩
  refine ⟨2*128^γ*C/δ^γ,by positivity,?_⟩
  intro U A H
  have hh := layer_estimate (data_bdd U H.measurable) U.bg hγ he hd hC (h H)
  dsimp only at hh
  rw [show 2+2*γ=p by unfold γ; ring] at hh
  have he' : e ≤ (1/2:ℝ)^γ/(16*128^γ) := min_le_right _ _
  have hu := hh.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 8))
      (div_nonneg (moment_nonneg ..) (by positivity))) le_rfl)
  field_simp at hu ⊢
  linarith

end InteriorLp

end
end LSV.Calibration.CIR
