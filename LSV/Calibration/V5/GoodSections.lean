/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Grade
import LSV.Calibration.V5.Generator

/-!
# Factor sections and the exceptional set in (10)

Evaluation on the diagonal uses that the second draw in (10) is
universal. The factor derivatives cost only one envelope factor.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {t x : ℝ}

theorem Grade.of_bound {f g : ℝ → ℝ} {j : ℕ} (hg : Grade P t j g)
    (hm : Measurable f) (h : ∀ᵐ y ∂volume.restrict d.I, |f y| ≤ g y) :
    Grade P t j f := by
  obtain ⟨K,hK,k⟩ := hg.bound
  refine ⟨hm,K,hK,?_⟩
  filter_upwards [h,k] with y hy hy'
  exact hy.trans ((le_abs_self _).trans hy')

theorem Grade.abs {f : ℝ → ℝ} {j : ℕ} (hf : Grade P t j f) :
    Grade P t j (fun y => |f y|) := by
  obtain ⟨K,hK,k⟩ := hf.bound
  exact ⟨hf.measurable.norm,K,hK,by simpa only [Real.norm_eq_abs,abs_abs] using k⟩

namespace Bounds

def Good (B : Bounds P D) (t x : ℝ) :=
  SectionDerivative d.I (fun y => d.eta (t,x,y)^2) (fun y => D.aY (t,x,y)) ∧
  SectionDerivative d.I (fun y => d.rho (t,x,y)*d.eta (t,x,y)*sqrt (d.normalized (t,x,y)))
    (fun y => D.kY (t,x,y)) ∧
  ∀ᵐ y ∂volume.restrict d.I, D.drift (t,x,y)^2 + D.mixed (t,x,y)^2 + D.l (t,x,y)^2 ≤
    (2*B.C)*P.R (t,y)

theorem good_sections (B : Bounds P D) :
    ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume, B.Good t x := by
  have hd : MeasurableSet d.domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
  have ht := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) ((ae_restrict_iff' hd).mp B.entropy)
  filter_upwards [ae_restrict_of_ae ht,D.factor,ae_restrict_mem measurableSet_Icc] with t h hf ht'
  have hx := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) h
  filter_upwards [hx,hf] with x hh hh'
  refine ⟨hh'.1,hh'.2,?_⟩
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet,ae_restrict_of_ae hh] with y hy hg
  have hu := hg ⟨ht',hy⟩ y hy
  let z := (t,x,y)
  have ho := d.gap_bounds (w := z) ⟨ht',hy⟩
  change (|d.b z| + d.eta z^2)^B.h + (D.drift z^2 + D.mixed z^2 +
    d.V z/d.V z*D.l z^2) / d.gap z ≤ B.C * (P.R (t,y)+P.R (t,y)) at hu
  rw [div_self (d.V_pos _ ht' _ _ hy).ne',one_mul] at hu
  have he := le_div_self (by positivity : 0 ≤ D.drift z^2 + D.mixed z^2 + D.l z^2) ho.1 ho.2
  linarith only [he,hu,Real.rpow_nonneg (by positivity : 0 ≤ |d.b z| + d.eta z^2) B.h]

theorem Good.derivatives {B : Bounds P D} (h : B.Good t x) (ht : t ∈ Icc 0 d.T) :
    Grade P t 1 (fun y => D.aY (t,x,y)) ∧ Grade P t 1 (fun y => D.kY (t,x,y)) ∧
    Grade P t 1 (fun y => D.l (t,x,y)) := by
  have hm : Measurable (fun y : ℝ => (t,x,y)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hr := (Grade.fields P ht).1.const_mul (2*B.C)
  have hb := Grade.growth B.factor_growth.1 ht x
  have he := Grade.growth B.factor_growth.2 ht x
  have hv := Grade.growth B.variance_growth.1 ht x
  refine ⟨(((hb.abs.const_mul 2).add he).add hr).of_bound (D.maY.comp hm) ?_,
    (hv.add hr).of_bound (D.mkY.comp hm) ?_,
    (((Grade.const 1).mono ht (Nat.zero_le 1)).add hr).of_bound (D.ml.comp hm) ?_⟩
  · filter_upwards [ae_restrict_mem d.isOpen.measurableSet,h.2.2] with y hy hk
    let z := (t,x,y)
    have ha : d.eta z * D.drift z = d.b z - D.aY z/2 :=
      mul_div_cancel₀ _ (d.eta_pos _ ht x y hy).ne'
    apply abs_le.mpr
    constructor <;> linarith only [hk,ha,sq_nonneg (D.mixed z),sq_nonneg (D.l z),
      sq_nonneg (d.eta z - D.drift z),sq_nonneg (d.eta z + D.drift z),
      le_abs_self (d.b z),neg_le_abs (d.b z)]
  · filter_upwards [ae_restrict_mem d.isOpen.measurableSet,h.2.2] with y hy hk
    let z := (t,x,y)
    have hp : 0 < d.normalized z := div_pos (d.V_pos _ ht x y hy) (d.scale.positive _)
    have ha : √(d.normalized z) * D.mixed z = D.kY z :=
      mul_div_cancel₀ _ (sqrt_pos_of_pos hp).ne'
    apply abs_le.mpr
    constructor <;> linarith only [hk,ha,sq_nonneg (D.drift z),sq_nonneg (D.l z),
      sq_nonneg (√(d.normalized z) - D.mixed z),sq_nonneg (√(d.normalized z) + D.mixed z),
      sq_sqrt hp.le,hp,sq_nonneg (D.mixed z)]
  filter_upwards [h.2.2] with y hy
  apply abs_le.mpr
  constructor <;> linarith only [hy,sq_nonneg (D.l (t,x,y) - 1),sq_nonneg (D.l (t,x,y) + 1),
    sq_nonneg (D.drift (t,x,y)),sq_nonneg (D.mixed (t,x,y)),sq_nonneg (D.l (t,x,y))]

end Bounds
end
end LSV.Calibration.V5
