/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorProduct

/-!
# Small commutator for zero-mean tests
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


theorem shifted {F : ℝ → ℝ} (hf : Continuous F)
    (hc : Continuous k) (hk : HasCompactSupport k) (x : ℝ) :
    Integrable (fun y => k (x-y)*F y) := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun t => x-t
      invFun := fun t => x-t
      left_inv := fun _ => sub_sub_cancel _ _
      right_inv := fun _ => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  exact ((hc.comp e.continuous).mul hf).integrable_of_hasCompactSupport (hk.comp_homeomorph e).mul_right

theorem error (Z : ZeroTest k (r*e) K) (ht₀ : t ∈ Ioc 0 T)
    (h : SmoothDate f s L t) (hL : 0 ≤ L) (hs : s ∈ Ioo (0:ℝ) 1) (hC : 0 < C) (hB : 0 < B)
    (hr' : r ≤ √T) (he₀ : e ∈ Ioc (0:ℝ) 1)
    (hq : SliceLaw (Q t) (fun y => q (t,y))) (hq' : Continuous (fun y => q (t,y)))
    (hb : q (t,x) ≤ B) (hi : ∀ y, |x-y| ≤ r*e → |q (t,y)-q (t,x)| ≤ C*B*e^s) :
    |weighted Q H.coeff k (t,x) - f (t,x)/2*plain Q (deriv k) (t,x)| ≤ K*(charge H s C L * B * e^s) := by
  have ht := Ioc_subset_Icc_self ht₀
  have hc := Z.smooth
  have hk := Z.compact
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hu : 0 < H.hi := H.positive.trans_le ((H.bounds _ ht x).1.trans (H.bounds _ ht x).2)
  have ha (y : ℝ) : |f (t,y)| ≤ H.hi := by
    rw [abs_of_pos (H.positive.trans_le (H.bounds t ht y).1)]
    exact (H.bounds _ ht y).2
  let g (y : ℝ) := (deriv k (x-y)*f (t,y)+k (x-y)*f (t,y))/2 -
    f (t,x)/2*(deriv k (x-y)*1)
  have hm : Measurable (fun y => f (t,y)) := H.measurable.comp (measurable_const.prodMk measurable_id)
  have he : weighted Q H.coeff k (t,x) - f (t,x)/2*plain Q (deriv k) (t,x) =
      ∫ y, g y ∂(Q t : Measure ℝ) := by
    have h₁ := scalarMeasureConvolution_slice_integrable (Q t) k _ hc.continuous hk hm H.hi ha x
    have h₂ := scalarMeasureConvolution_slice_integrable (Q t) (deriv k) _ hd.continuous hk.deriv hm H.hi ha x
    have h₃ := scalarMeasureConvolution_slice_integrable (Q t) (deriv k) (fun _ => 1)
      hd.continuous hk.deriv measurable_const 1 (by simp) x
    unfold weighted plain averageLaw scalarMeasureConvolution g
    simp only [H.coeff_eq ht]
    rw [integral_sub ((h₂.fun_add h₁).div_const _) (h₃.const_mul _),integral_div,
      integral_add h₂ h₁,integral_const_mul]
  obtain ⟨hb₁,l,hb₂⟩ := product H ht₀ h hL hs hC hB hr' he₀ (hq.pos x) hb hi
  have hp := he₀.1
  have hv : 0 ≤ charge H s C L * B * e^s := by unfold charge; positivity
  have hf := (H.lip t ht).continuous
  have h₁ := Z.bound (hf.mul hq') hv hb₁
  have h₂ := Z.linear ((hf.sub continuous_const).mul hq') hv l hb₂
  rw [he,hq.integral]
  have hw : (fun y => q (t,y) * g y) = fun y =>
      (k (x-y)*(f (t,y)*q (t,y)) + deriv k (x-y)*((f (t,y)-f (t,x))*q (t,y)))/2 := by
    funext y
    unfold g
    ring
  rw [hw,integral_div,integral_add (shifted (F := fun y => f (t,y)*q (t,y)) (hf.mul hq') hc.continuous hk x)
    (shifted (F := fun y => (f (t,y)-f (t,x))*q (t,y)) ((hf.sub continuous_const).mul hq') hd.continuous hk.deriv x),
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Morrey

end
end LSV.Calibration.CIR
