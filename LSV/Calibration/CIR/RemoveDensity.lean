/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalTranslation

/-!
# Pass from price-law bounds to Lebesgue bounds on compact price windows
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity)
theorem Window.remove_density {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q)
    {t c : ℝ} (ht : t ∈ Ioc 0 T) (hc : 0 < c) {J : Set ℝ}
    (hq : ∀ x ∈ J, c ≤ q.q (t,x)) (hJ : MeasurableSet J)
    {f g : ℝ → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hi : Integrable g (Q t : Measure ℝ)) (h : ∀ x, f x ≤ g x) :
    IntegrableOn f J ∧ (∫ x in J, f x) ≤ (∫ x, g x ∂(Q t : Measure ℝ))/c := by
  obtain ⟨hl,he⟩ := Score.density_integral q ht hi
  have hh : ∀ᵐ x ∂volume.restrict J, f x ≤ q.q (t,x)*g x/c := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    rw [le_div_iff₀' hc]
    exact mul_le_mul (hq x hx) (h x) (hp x) (q.positive _ ht _).le
  have hj : IntegrableOn f J :=
    (hl.integrableOn.div_const c).mono' hf.aestronglyMeasurable
      (hh.mono fun x hx => (Real.norm_of_nonneg (hp x)).trans_le hx)
  have hk := integral_mono_ae hj (hl.integrableOn.div_const c) hh
  rw [integral_div] at hk
  have hn := setIntegral_le_integral (s := J) hl (ae_of_all _ fun x =>
    mul_nonneg (q.positive t ht x).le ((hp x).trans (h x)))
  exact ⟨hj,hk.trans (div_le_div_of_nonneg_right (hn.trans_eq he) hc.le)⟩

variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}
namespace Sequence
variable (F : Sequence D P μ φ) (q : PriceDensity D.T F.Z.Q)
  (n : ℕ) (t : D.Time) {c : ℝ} (hc : 0 < c) {J : Set ℝ}
  (hq : ∀ x ∈ J, c ≤ q.q (t,x)) (hJ : MeasurableSet J)

include q hc hq hJ in
theorem window_X :
    IntegrableOn (fun x => (F.A n).X (F.input n t x)) J ∧
    (∫ x in J, (F.A n).X (F.input n t x)) ≤ F.energyOn n t/c := by
  rw [F.energyOn_eq]
  have hm := (F.A n).measurable_X.comp
    ((F.input_continuous n).measurable.comp (measurable_const (a := t) |>.prodMk measurable_id))
  refine Window.remove_density q t.2 hc hq hJ hm (fun x => (F.A n).X_nonneg _)
    (F.energyOn_bound n t.2.1 t le_rfl).1 (fun x => ?_)
  exact (le_add_of_nonneg_right ((F.A n).I_nonneg _ F.B)).trans
    (le_add_of_nonneg_left (Slice.moment_nonneg _ _))

include q hc hq hJ in
theorem window_tail {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    IntegrableOn (fun x => ((F.A n).slice (F.input n t x)).tailError r L) J ∧
    (∫ x in J, ((F.A n).slice (F.input n t x)).tailError r L) ≤
      (2*r^F.α*F.energyOn n t + 2/L*F.K)/c := by
  let A := F.A n
  let u x := A.M (F.input n t x)
  have hu := A.mean_cost (F.Z.Q t) (D.temp F.m t) (F.dual n t)
  have hi : Integrable u (F.Z.Q t : Measure ℝ) := hu.1
  have he := (F.energyOn_bound n t.2.1 t le_rfl).1
  have hh := (he.const_mul (2*r^F.α)).fun_add (hi.const_mul (2/L))
  have hz : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
  have hm : Measurable (fun x => (A.slice (F.input n t x)).tailError r L) :=
    (measurable_const.mul ((F.low_measurable n r).comp hz)).add
      (measurable_const.mul (A.M_continuous.measurable.comp ((F.input_continuous n).measurable.comp hz)))
  have hb (x : ℝ) : (A.slice (F.input n t x)).tailError r L ≤
      2*r^F.α*F.localCost n (t,x)+2/L*u x := by
    rw [Slice.tailError,mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (((A.slice (F.input n t x)).low_bound hr F.positive F.shape).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (A.plainFisher_nonneg F.B _))
          (rpow_pos_of_pos hr _).le)) two_pos.le) _
  obtain ⟨hj,hk⟩ := Window.remove_density q t.2 hc hq hJ hm
    (fun _ => Slice.tailError_nonneg _ _ hL) hh hb
  rw [integral_add (he.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,← F.energyOn_eq] at hk
  exact ⟨hj,hk.trans (div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (hu.2.2.trans (F.split_bound n t).1) (by positivity)) _) hc.le)⟩

end Sequence

end
end LSV.Calibration.CIR
