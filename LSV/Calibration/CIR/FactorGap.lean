/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorSlide
import LSV.Calibration.CIR.PriceTranslation

/-!
# Uniform vertical translations on strips for both energy regimes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


def factorModulus (r d : ℝ) :=
  2*(r^F.α+slopeBound P F.U.mode r*d)

variable {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
include hr hd

theorem factor_gap_point (n : ℕ) (t : D.Time) (x : ℝ) :
    (∫ y, |F.planeDensity n t ((x,y)+(0,d)) - F.planeDensity n t (x,y)|) ≤
      F.q.q (t,x)*(F.factorModulus r d*(1+F.localCost n (t,x))) := by
  let A := F.A n
  let w := F.input n t x
  let S := A.slice w
  have hc := slopeBound_pos P F.U.mode hr
  have hl : S.moment (-F.α) ≤ F.localCost n (t,x) :=
    le_add_of_nonneg_right (A.plainFisher_nonneg F.B w)
  have hi : A.I w F.B ≤ F.localCost n (t,x) :=
    (le_add_of_nonneg_left (A.X_nonneg w)).trans
      (le_add_of_nonneg_left (S.moment_nonneg _))
  simp only [Prod.mk_add_mk,add_zero,F.planeDensity_eq,← mul_sub,abs_mul,
    abs_of_pos (F.q.positive _ t.2 x),integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (F.q.positive _ t.2 x).le
  refine (A.factor_distance w F.B F.polynomial hr hd).trans ?_
  unfold factorModulus
  rw [mul_assoc (2:ℝ),add_mul,mul_assoc (slopeBound _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add ((S.low_bound hr F.positive F.shape).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hl.trans (le_add_of_nonneg_left zero_le_one))
      (rpow_nonneg hr.le _)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hd) hc.le

theorem factor_gap (n : ℕ) (t : D.Time) :
    F.gap n (0,d) t ≤ F.factorModulus r d*(1+F.energyOn n t) := by
  have hp := F.planeDensity_integrable n t
  have hi : Integrable (fun z => |F.planeDensity n t (z+(0,d))-F.planeDensity n t z|)
      ((volume : Measure ℝ).prod volume) :=
    ((global_spatial_translation_integrable _ hp (0,d)).1.sub hp).abs
  have hj := (F.energyOn_bound n t.2.1 t le_rfl).1
  obtain ⟨hk,he⟩ := Score.density_integral F.q t.2
    (((integrable_const 1).fun_add hj).const_mul (F.factorModulus r d))
  refine (integral_prod _ hi).trans_le ((integral_mono hi.integral_prod_left hk
    (F.factor_gap_point hr hd n t)).trans_eq (he.trans ?_))
  rw [integral_const_mul,integral_add (integrable_const _) hj,integral_const,
    probReal_univ,one_smul,F.energyOn_eq]

theorem factor_gap_strip {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T) (n : ℕ) :
    (∫ t in Icc τ D.T, F.gap n (0,d) t) ≤ F.factorModulus r d*(D.T-τ+F.stripCap τ) := by
  obtain ⟨hi,hb⟩ := F.strip_budget n hτ
  refine (integral_mono_ae (F.gap_integrable n (0,d) hτ)
    (((integrable_const 1).fun_add hi).const_mul (F.factorModulus r d)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact F.factor_gap hr hd n ⟨t,hτ.1.trans_le ht.1,ht.2⟩
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,Measure.real,
    Measure.restrict_apply_univ,← Measure.real,volume_real_Icc,max_eq_left (sub_nonneg.mpr hτ.2),
    smul_eq_mul,mul_one]
  have hc := slopeBound_pos P F.U.mode hr
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by unfold factorModulus; positivity)

omit hr hd in
theorem factor_gap_small {τ ε : ℝ} (hτ : τ ∈ Ioc 0 D.T) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ n : ℕ, (∫ t in Icc τ D.T, F.gap n (0,h) t) < ε := by
  let K := D.T-τ+F.stripCap τ
  have hh := F.positive
  have hc : Continuous (fun x : ℝ => 2*x^F.α*K) := by
    fun_prop (disch := first | exact hh.le | exact Or.inr hh.le)
  have hz : 2*(0:ℝ)^F.α*K < ε := by simpa [Real.zero_rpow hh.ne'] using he
  obtain ⟨s,hs,hs'⟩ := (((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (gt_mem_nhds hz)).and self_mem_nhdsWithin).exists
  have hl : F.factorModulus s 0*K < ε := by simpa [factorModulus] using hs
  have hj : Continuous (fun x => F.factorModulus s x*K) := by unfold factorModulus; fun_prop
  filter_upwards [hj.continuousWithinAt.eventually (gt_mem_nhds hl), self_mem_nhdsWithin] with h hb hd n
  exact (F.factor_gap_strip hs' hd hτ n).trans_lt hb

end Sequence

end
end LSV.Calibration.CIR
