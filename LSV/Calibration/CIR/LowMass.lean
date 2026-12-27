/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StripBound

/-!
# Small-factor mass on a positive time strip for both families of approximations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice)

def low (r : ℝ) := ∫ y, (Iio r).indicator S.u y ∂ray

theorem low_nonneg (r : ℝ) : 0 ≤ S.low r := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases h : y ∈ Iio r
  · rw [indicator_of_mem h]; exact (S.u_pos hy).le
  · rw [indicator_of_notMem h]; exact le_rfl

theorem low_bound {r α : ℝ} (hr : 0 < r) (ha : 0 < α) (hα : α < S.ν) :
    S.low r ≤ r^α*S.moment (-α) := by
  rw [low,moment,← integral_const_mul]
  refine integral_mono_ae (S.integrable.indicator measurableSet_Iio)
    ((S.power_integrable (p := -α) (by linarith)).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := S.u_pos hy
  change 0 < y at hy
  by_cases h : y ∈ Iio r
  · rw [indicator_of_mem h,rpow_neg hy.le,← mul_assoc,← div_eq_mul_inv]
    exact le_mul_of_one_le_left hp.le ((one_le_div (by positivity)).mpr
      (rpow_le_rpow hy.le (le_of_lt h) ha.le))
  · rw [indicator_of_notMem h]
    positivity

end Slice

variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}
namespace Sequence
variable (F : Sequence D P μ φ)

def low (n : ℕ) (r : ℝ) (z : D.Time × ℝ) :=
  ((F.A n).slice (F.input n z.1 z.2)).low r

theorem low_measurable (n : ℕ) (r : ℝ) : Measurable (F.low n r) := by
  have hi := (F.input_continuous n).measurable
  have hm := (F.A n).u_measurable.comp ((hi.comp measurable_fst).prodMk measurable_snd)
  have he := hm.indicator (measurable_snd (measurableSet_Iio (a := r)))
  have hh := (he.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable
  simp only [Function.comp_def,indicator,mem_preimage] at hh
  exact hh

def lowMass (n : ℕ) (r : ℝ) := (F.J n).average (F.low n r)

theorem lowMass_bound (n : ℕ) {r : ℝ} (hr : 0 < r) (t : D.Time) :
    F.lowMass n r t ≤ r^F.α * F.energyOn n t := by
  have hp := rpow_pos_of_pos hr F.α
  have hh (x : ℝ) : F.low n r (t,x) ≤ r^F.α * F.localCost n (t,x) :=
    (((F.A n).slice (F.input n t x)).low_bound hr F.positive F.shape).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        ((F.A n).plainFisher_nonneg F.B _)) hp.le)
  have hi := ((F.energyOn_bound n t.2.1 t le_rfl).1).const_mul (r^F.α)
  have hm : Measurable (fun x => F.low n r (t,x)) :=
    (F.low_measurable n r).comp (measurable_const.prodMk measurable_id)
  have hj := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (show 0 ≤ F.low n r (t,x) from Slice.low_nonneg _ _)]
    exact hh x)
  rw [F.energyOn_eq,← integral_const_mul]
  unfold lowMass Scheme.average Scheme.extend
  rw [dite_eq_left (show t.val ∈ Ioc 0 (F.J n).D.T from t.2)]
  exact integral_mono hj hi hh

theorem lowMass_strip (n : ℕ) {τ r : ℝ} (hτ : τ ∈ Ioc 0 D.T) (hr : 0 < r) :
    IntegrableOn (F.lowMass n r) (Icc τ D.T) ∧
    (∫ s in Icc τ D.T, F.lowMass n r s) ≤ r^F.α*F.stripCap τ := by
  obtain ⟨hi,hb⟩ := F.strip_budget n hτ
  have hj := hi.const_mul (r^F.α)
  have hh : ∀ᵐ s ∂volume.restrict (Icc τ D.T), F.lowMass n r s ≤ r^F.α*F.energyOn n s :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      F.lowMass_bound n hr ⟨s,hτ.1.trans_le hs.1,hs.2⟩
  have hp (s : ℝ) : 0 ≤ F.lowMass n r s :=
    (F.J n).average_nonneg (fun _ => Slice.low_nonneg _ _) s
  have hm : Measurable (F.lowMass n r) :=
    (F.J n).average_measurable F.equation (F.low_measurable n r)
  have hk := hj.mono' hm.aestronglyMeasurable
    (hh.mono fun s hs => (Real.norm_of_nonneg (hp s)).trans_le hs)
  have he := integral_mono_ae hk hj hh
  rw [integral_const_mul] at he
  exact ⟨hk,he.trans (mul_le_mul_of_nonneg_left hb (rpow_pos_of_pos hr _).le)⟩

end Sequence

end
end LSV.Calibration.CIR
