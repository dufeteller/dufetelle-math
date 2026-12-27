/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Multiplicative

/-!
# Weighted bounds and strong realization in Remark 1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Multiplicative
variable (H : Interval.Multiplicative) {m : ℝ} (hm : 2 < m)

theorem bounds :
    ∃ B : Bounds (potential H hm) (directions H), B.betaMax = ↑(m/2) := by
  obtain ⟨B,hB⟩ := H.bounds hm
  let g := 1-H.ρmax
  have hg : 0 < g := sub_pos.mpr H.gap
  have hgap (w : Point) (hw : w ∈ (data H).domain) : g ≤ (data H).gap w :=
    sub_le_sub_left (H.corr _ hw.1 _) _
  have g1 : g ≤ 1 := sub_le_self _ ((abs_nonneg _).trans
    (H.corr 0 (left_mem_Icc.mpr H.Tpos.le) 0))
  refine ⟨⟨B.h,B.betaMax,B.one_lt,B.lt_max,B.C/g,div_pos B.positive hg,?_,?_,?_⟩,hB⟩
  · rintro ⟨t,x,y⟩ hw z hz
    refine (B.growth _ hw.1 x _ hw.2 _ hz).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hg).mpr (mul_le_of_le_one_right B.positive.le g1)) ?_)
    exact add_nonneg ((H.potential hm).R_pos hw.1 hw.2).le ((H.potential hm).R_pos hw.1 hz).le
  · have hd : MeasurableSet (data H).domain :=
      (measurable_fst measurableSet_Icc).inter
        ((measurable_snd.comp measurable_snd) (data H).isOpen.measurableSet)
    filter_upwards [B.entropy,ae_restrict_mem hd] with w he hw z hz
    rw [mixed]
    have hv : 0 < (data H).ratio w z :=
      div_pos ((data H).V_pos _ hw.1 _ _ hw.2) ((data H).V_pos _ hw.1 _ _ hz)
    refine le_trans (add_le_add (show (|(data H).b w| + (data H).eta w^2)^B.h ≤
      (|(data H).b w| + (data H).eta w^2)^B.h / g from
      (le_div_iff₀ hg).mpr (mul_le_of_le_one_right (by positivity) g1))
      (div_le_div_of_nonneg_left (by positivity) hg (hgap w hw))) ?_
    rw [← add_div,div_mul_eq_mul_div,← add_assoc,← add_assoc]
    exact div_le_div_of_nonneg_right (he _ hz) hg.le
  intro β hb hb'
  obtain ⟨C,hC,h⟩ := B.powers β hb hb'
  have hb0 : 0 < β := by linarith
  refine ⟨g^(-β)*C,by positivity,?_⟩
  rintro ⟨t,x,y⟩ hw z hz
  have ha := (data H).eta_pos _ hw.1 x _ hw.2
  have hr : 0 < (data H).ratio (t,x,y) z :=
    div_pos ((data H).V_pos _ hw.1 _ _ hw.2) ((data H).V_pos _ hw.1 _ _ hz)
  have hy := hgap (t,x,y) hw
  have hz' := hgap (t,x,z) ⟨hw.1,hz⟩
  refine le_trans (add_le_add
    (rpow_le_rpow_of_nonpos (mul_pos hg (sq_pos_of_pos ha))
      (mul_le_mul_of_nonneg_right hy (sq_nonneg _)) (neg_nonpos.mpr hb0.le))
    (rpow_le_rpow (div_nonneg hr.le (hg.le.trans hz'))
      (div_le_div_of_nonneg_left hr.le hg hz') hb0.le)) ?_
  rw [Real.mul_rpow hg.le (sq_nonneg _),Real.div_rpow hr.le hg.le,
    div_eq_mul_inv,← Real.rpow_neg hg.le,mul_comm _ (g^(-β)),← mul_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := h t hw.1 x y hw.2 z hz
  rw [show -2*β = 2*(-β) by ring,Real.rpow_mul (show 0 ≤ H.model.eta (t,x,y) from ha.le),Real.rpow_two] at h'
  exact h'

/-- The selected law has the full exponent range for every price-dependent
correlation. A deterministic correlation gives the strong version. -/
theorem existence.{u} (A : Target (data H)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hi : Interval.Multiplicative.Initial μ m) :
    ∃ B : Bounds (potential H hm) (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*m/(m+2)) ∧
      ∃ S : Solution A B μ (A.prices μ), Selected S ∧ S.Calibrated ∧
        ((∀ t ∈ Icc 0 H.T, ∀ x, H.ρ (t,x) = H.ρ (t,0)) → StronglyRealizable.{u} S) := by
  obtain ⟨B,hB⟩ := bounds H hm
  have hc := B.scaleIntegrable_of_bounded (A.prices μ) (C := scale H) (fun _ => le_rfl)
  obtain ⟨S,hS,he⟩ := weak_existence A B (H.initial hm hi) hc
  refine ⟨B,fun r => ?_,S,hS,he,fun hr => hS.strongly_realizable (H.autonomous hr) (unique H μ) hc⟩
  rw [Bounds.allows_finite hB,show 2*(m/2)/(1+m/2) = 2*m/(m+2) by
    have : 0 < m := by linarith
    field_simp
    ring]

end Multiplicative

end
end LSV.Calibration.V5
