/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorError

/-!
# Interior equation at the scale of a fractional difference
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


def fee (H : Elliptic f T) (s C L K : ℝ) :=
  K*C + √T*K*charge H s C L

theorem control (hQ : PriceEquation f T Q) (Z : ZeroTest k (r*e) K)
    (hl : ∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y)))
    (hc : ∀ t ∈ Ioc 0 T, Continuous (fun y => q (t,y)))
    (h : ∀ t, SmoothDate f s L t) (hL : 0 ≤ L) (hs : s ∈ Ioo (0:ℝ) 1) (hC : 0 < C)
    (hK : 0 < K) (hr : 0 < r) (ht : z.1-r^2 > 0) (ht' : z.1 ≤ T)
    (he : e ∈ Ioc (0:ℝ) (1/8)) (hB : 0 < B) (hb : Local q z s r B C) :
    ∃ (U : Flow) (A : Field), U.v = (fun w => r*weighted Q H.coeff k (zoom z r w)) ∧
      Controlled (H.lo/2) (H.hi/2) ((H.K:ℝ)*√T) (B*(fee H s C L K * e^s)) U A := by
  obtain ⟨U,hg,hu,hv⟩ := flow H hQ Z.smooth Z.compact hr ht ht'
  have hT : 0 ≤ T := by nlinarith
  have hrT : r ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
  let A (w : Pt) := H.coeff (zoom z r w)/2
  have hdate (w : Pt) (hw : w ∈ box 1) : (zoom z r w).1 ∈ Ioc 0 T :=
    ⟨ht.trans_le (zoom_mem z hr hw).1.1,(zoom_mem z hr hw).1.2.trans ht'⟩
  have hi (w : Pt) (hw : w ∈ box 1) : ∀ y, |(zoom z r w).2-y| ≤ r*e →
      |q ((zoom z r w).1,y)-q (zoom z r w)| ≤ C*B*e^s := by
    intro y hy
    refine (hb _ (zoom_mem z hr hw) y (hy.trans (by nlinarith [he.2]))).2.trans ?_
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      ((div_le_iff₀ hr).mpr (by linarith)) hs.1.le) (by positivity)
  have he' := he.1
  have hp := H.positive.trans_le ((H.bounds 0 ⟨le_rfl,hT⟩ 0).1.trans (H.bounds 0 ⟨le_rfl,hT⟩ 0).2)
  have hm : 0 ≤ charge H s C L := by unfold charge; positivity
  refine ⟨U,A,hv,half_pos H.positive,by positivity,by unfold fee; positivity,?_,?_,?_,?_,?_⟩
  · have hh := H.coeff_bdd.comp (zoom_cont z r).measurable
    obtain ⟨C,hC,h⟩ := hh.bound
    refine ⟨hh.meas.div_const _,C/2,by positivity,fun w => ?_⟩
    unfold A
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact h _
  · intro w hw
    have h := Ioc_subset_Icc_self (hdate w hw)
    unfold A
    rw [H.coeff_eq h]
    exact ⟨by linarith [(H.bounds _ h (zoom z r w).2).1],
      by linarith [(H.bounds _ h (zoom z r w).2).2]⟩
  · intro t h x hx' y _
    have ht₀ := Ioc_subset_Icc_self (hdate (t,x) ⟨h,hx'⟩)
    have h₀ : z.1+r^2*t ∈ Icc 0 T := ht₀
    have hh := (H.lip _ h₀).dist_le_mul (z.2+r*x) (z.2+r*y)
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr] at hh
    simp only [A,zoom,H.coeff_eq h₀,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hk : (H.K:ℝ) * (r*|x-y|) ≤ H.K * √T * |x-y| := by rw [← mul_assoc]; gcongr
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans (hh.trans hk)
  · intro w hw
    have hh := hl _ (hdate w hw)
    rw [hu]
    simp only [Function.comp_apply,plain,averageLaw,scalarMeasureConvolution,mul_one,hh.integral]
    simp_rw [mul_comm (q _)]
    refine (Z.bound (hc _ (hdate w hw)) (by positivity) (hi w hw)).trans ?_
    unfold fee
    linarith only [show 0 ≤ √T*K*charge H s C L*B*e^s by positivity]
  intro w hw
  have ht₀ := hdate w hw
  have h₀ : q (zoom z r w) ≤ B := (hb _ (zoom_mem z hr hw) (zoom z r w).2 (by rw [sub_self,abs_zero]; positivity)).1
  have hh := error H Z ht₀ (h _) hL (by assumption) hC hB hrT
    ⟨he.1,by linarith [he.2]⟩ (hl _ ht₀) (hc _ ht₀) h₀ (hi w hw)
  unfold Flow.error A
  rw [hg,hv,H.coeff_eq (Ioc_subset_Icc_self ht₀)]
  dsimp only
  rw [mul_left_comm _ r,← mul_sub,abs_mul,abs_of_pos hr]
  refine (mul_le_mul hrT hh (abs_nonneg _) (sqrt_nonneg _)).trans ?_
  unfold fee
  linarith only [show 0 ≤ K*C*B*e^s by positivity]

end Morrey

end
end LSV.Calibration.CIR
