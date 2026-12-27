/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.IntegratedRate
import LSV.Interval.Gradient

/-!
# From dissipative coordinates to joint score powers, (50)
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

private theorem power_add {r : ℝ} (hr : 1 < r) (s u : ℝ) :
    |s + u|^r ≤ 2^(r-1) * (|s|^r + |u|^r) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le s u) (zero_le_one.trans hr.le)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨|s|,abs_nonneg _⟩ : NNReal) (⟨|u|,abs_nonneg _⟩ : NNReal) hr.le

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (B : Bounds P D) (H : Target d) {r : ℝ}

def tiltedPowers (r : ℝ) (z : Inputs d ι) (y : ℝ) :=
  |(z.1:ℝ) * A.centered φ z y|^r + |(z.1:ℝ) * A.vertical φ z y|^r

def scorePowers (r : ℝ) (z : Inputs d ι) (S y : ℝ) :=
  |(z.1:ℝ) * (S + A.ordinary φ z y)|^r + |(z.1:ℝ) * A.vertical φ z y|^r

include hL B in
theorem recenter_powers (hr : 1 < r) (z : Inputs d ι) (S : ℝ)
    (hi : Integrable (A.tiltedPowers φ r z) (A.law z)) :
    let m := (A.law z)
    Integrable (A.scorePowers φ r z S) m ∧
    (∫ y, A.scorePowers φ r z S y ∂m) ≤
      2^(r-1)*|(z.1:ℝ)*S|^r + (2^(r-1)*2^r+1)*(∫ y, A.tiltedPowers φ r z y ∂m) := by
  intro m
  let f (y : ℝ) := (z.1:ℝ) * A.ordinary φ z y
  let c := (z.1:ℝ) * (∫ w, A.weight z w * A.ordinary φ z w ∂A.law z)
  let g := A.tiltedPowers φ r z
  have hf : Integrable f m :=
    (A.integrable_grade hL (z := z) ((grade_rawPrice φ P z).sub (Grade.const _))
      (by decide)).const_mul _
  have he : (∫ y, f y ∂m) = 0 := by
    unfold f m
    rw [integral_const_mul,(A.centerings φ hL B z).1,mul_zero]
  have hb (y : ℝ) : |f y-c|^r ≤ g y := by
    have hu : f y-c = (z.1:ℝ) * A.centered φ z y := by
      rw [(A.centerings φ hL B z).2.2]
      unfold f c
      ring
    rw [hu]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hj : Integrable (fun y => |f y-c|^r) m := by
    refine hi.mono' ((hf.aemeasurable.sub aemeasurable_const).norm.pow_const r).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_le (hb y)
  obtain ⟨_,hk,hk'⟩ := LSV.Interval.recenter_score hr f c hf he hj
  have hu := hk'.trans (mul_le_mul_of_nonneg_left (integral_mono hj hi hb) (by positivity))
  let G (y : ℝ) := 2^(r-1) * (|(z.1:ℝ)*S|^r + |f y|^r) + g y
  have hi' : Integrable (fun _ : ℝ => |(z.1:ℝ)*S|^r) m := integrable_const _
  have hG : Integrable G m := (((hi'.fun_add hk).const_mul _).fun_add hi)
  have hl (y : ℝ) : A.scorePowers φ r z S y ≤ G y := by
    have hh : (z.1:ℝ) * (S + A.ordinary φ z y) = (z.1:ℝ)*S + f y := mul_add _ _ _
    rw [scorePowers,hh]
    exact add_le_add (power_add hr _ _) (le_add_of_nonneg_left
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hs : Integrable (A.scorePowers φ r z S) m := by
    refine hG.mono' (((measurable_const.mul (measurable_const.add
      ((grade_rawPrice φ P z).measurable.sub measurable_const))).norm.pow_const r).add
      ((measurable_const.mul (A.grade_vertical φ z).1.measurable).norm.pow_const r)).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (show 0 ≤ A.scorePowers φ r z S y by
      unfold scorePowers; positivity)).trans_le (hl y)
  refine ⟨hs,(integral_mono hs hG hl).trans ?_⟩
  unfold G g
  rw [integral_add ((hi'.fun_add hk).const_mul _) hi,integral_const_mul,integral_add hi' hk,
    integral_const,probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^(r-1))]


include hL B H in
theorem remove_weights (hr : B.Allows r) (z : Inputs d ι) {y : ℝ} (hy : y ∈ d.I) :
    A.tiltedPowers φ r z y ≤
      (H.amin⁻¹ + 1)*(z.1:ℝ)^2 * A.dissipation φ z y +
        B.cost (r/(2-r)) (A.mean d.normalized z) (z.1,z.2.2,y) := by
  let w : Point := (z.1,z.2.2,y)
  have ht := Ioc_subset_Icc_self z.1.property
  have ho : 0 < d.gap w := (Data.gap_bounds (d := d) (w := w) ⟨ht,hy⟩).1
  have ha : H.amin ≤ d.localRate z := (H.bounds _ ht z.2.2).1
  have hv : 0 < d.normalized w := div_pos (d.V_pos _ ht _ y hy) (d.scale.positive _)
  have hw := A.weight_pos hL B z hy
  have hη : 0 < d.eta w := d.eta_pos _ ht _ _ hy
  apply (unweighted_scores hr.1 hr.2.1 ho (H.amin_pos.trans_le ha) hw hη
    ((z.1:ℝ) * A.centered φ z y) ((z.1:ℝ) * A.vertical φ z y)).trans
  apply add_le_add
  · have hi := one_div_le_one_div_of_le H.amin_pos ha
    simp only [one_div] at hi
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_left hi 1) ho.le) (by positivity)).trans ?_
    unfold dissipation Data.dissipation Data.square horizontal
    dsimp only [w]
    exact le_of_eq (by ring)
  · change _ ≤ B.cost _ _ w
    have hu : 0 ≤ (D.drift w^2 + D.mixed w^2 + A.weight z y * D.l w^2) / d.gap w :=
      by positivity
    unfold Bounds.cost
    dsimp only
    apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg (by positivity) _)
    apply le_add_of_le_of_nonneg _ hu
    apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg (inv_nonneg.mpr hv.le) _)
    exact le_add_of_nonneg_right (Real.rpow_nonneg hv.le _)

end Stage
/-- Conditional estimate. Both exponents are strictly inside the admissible range,
including when the endpoint is infinite. -/
theorem Bounds.fibre_powers (B : Bounds P D) (H : Target d) {r : ℝ} (hr : B.Allows r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
      ∀ {ι : Type} [Fintype ι] (A : Stage P ι) (φ : ι → smoothCompactTests),
      A.t = t → (P.rate + 4*P.alpha)*d.T^2 ≤ A.L → ∀ (v : ι → ℝ) (S : ℝ),
      let z := A.input v x
      Integrable (A.scorePowers φ r z S) (A.law z) ∧
      (∫ y, A.scorePowers φ r z S y ∂A.law z) ≤
        2^(r-1)*|t*S|^r + (2^(r-1)*2^r+1)*
          ((H.amin⁻¹ + 1)*t^2*A.dissipationMean φ z + C*A.mean (Potential.lift P.R) z) := by
  have hb : 1 < r/(2-r) := (lt_div_iff₀ (sub_pos.mpr hr.2.1)).mpr (by linarith [hr.1])
  obtain ⟨C,hC,h⟩ := B.coefficient_control hb hr.2.2
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  intro ι inst A φ hA hL v S
  subst t
  let z := A.input v x
  have hr' := A.integrable_grade hL (z := z)
    (Grade.fields P (Ioc_subset_Icc_self A.ht)).1 (by decide)
  have hc := hx _ inferInstance (A.law_ac z) hr'
  dsimp only at hc
  have hm : A.mean d.normalized z = ∫ y, d.normalized (A.t,x,y) ∂A.law z := A.mean_law _ z
  rw [← hm] at hc
  obtain ⟨_,_,hi,he⟩ := hc
  have hd : Integrable (A.dissipation φ z) (A.law z) :=
    d.dissipation_integrable (Ioc_subset_Icc_self A.ht) (A.supported z)
      (A.squares φ hL B H z).2
  let a := (H.amin⁻¹ + 1)*A.t^2
  have hj := (hd.const_mul a).fun_add hi
  have hk : Integrable (A.tiltedPowers φ r z) (A.law z) := by
    refine hj.mono' ?_ ?_
    · exact (((measurable_const.mul (A.grade_centered φ z).measurable).norm.pow_const r).add
        ((measurable_const.mul (A.grade_vertical φ z).1.measurable).norm.pow_const r)).aestronglyMeasurable
    filter_upwards [A.supported z] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ A.tiltedPowers φ r z y by
      unfold Stage.tiltedPowers; positivity)]
    exact A.remove_weights φ hL B H hr z hy
  have hl := integral_mono_ae hk hj
    ((A.supported z).mono fun y hy => A.remove_weights φ hL B H hr z hy)
  rw [integral_add (hd.const_mul _) hi,integral_const_mul] at hl
  obtain ⟨hu,hw⟩ := A.recenter_powers φ hL B hr.1 z S hk
  refine ⟨hu,hw.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)⟩
  rw [A.mean_law]
  exact hl.trans (add_le_add_right he _)

end
end LSV.Calibration.V5
