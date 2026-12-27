/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.HestonData
import LSV.Corollaries.Positive

/-!
# Corollary 3 · Heston–LSV with time-dependent parameters
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace HestonData
variable (H : HestonData)

def C := 1+H.K+H.K^2

theorem one_le_C : 1 ≤ H.C := by unfold C; nlinarith [H.Kpos]

theorem K_le_C : H.K ≤ H.C := by unfold C; nlinarith

theorem Cpos : 0 < H.C := zero_lt_one.trans_le H.one_le_C

theorem drift_bound {w : Point} (hw : w ∈ H.model.domain) :
    |H.model.b w| ≤ H.C*(1+w.2.2) := by
  have ht : w.1 ∈ Icc 0 H.T := hw.1
  have hy : 0 < w.2.2 := hw.2
  obtain ⟨hk,hk'⟩ := H.kappa _ ht
  obtain ⟨ht,hθ⟩ := H.theta _ ht
  change |H.κ w.1 * (H.θ w.1 - w.2.2)| ≤ _
  rw [abs_mul,abs_of_pos hk]
  have h : |H.θ w.1-w.2.2| ≤ H.K+w.2.2 := abs_le.mpr ⟨by linarith,by linarith⟩
  apply (mul_le_mul hk' h (abs_nonneg _) H.Kpos.le).trans
  have hi := mul_le_mul_of_nonneg_right H.K_le_C hy.le
  have hh : H.K^2 ≤ H.C := by unfold C; linarith [H.Kpos]
  nlinarith only [hi,hh]

def profile (hi : 1 < H.index) : PositiveProfile H.sections H.index 1 0 where
  half := rfl
  ms := H.mx.comp measurable_fst
  diffusion := fun _ _ => rfl
  gamma := zero_le_one
  omega := le_rfl
  strict := by simpa [gStar]
  feller := H.localFeller
  C := H.C
  c := min 1 H.c
  Cpos := H.Cpos
  cpos := lt_min one_pos H.cpos
  m := 1
  lam := 0
  e := 0
  u := 0
  v := 1
  m0 := zero_le_one
  lam0 := le_rfl
  e0 := le_rfl
  u0 := le_rfl
  v0 := zero_le_one
  drift := fun _ hw => (le_abs_self _).trans (H.drift_bound hw)
  absolute := by
    intro w hw
    rw [rpow_one]
    exact H.drift_bound hw
  lower := by
    intro w hw
    rw [rpow_zero,div_one]
    exact (min_le_right _ H.c).trans (H.xi _ hw.1).1
  upper := by
    intro w hw
    have hy : 0 < w.2.2 := hw.2
    exact ((H.xi _ hw.1).2.trans H.K_le_C).trans
      (le_mul_of_one_le_right H.Cpos.le (Real.one_le_sqrt.mpr (by linarith)))
  minorant := by
    intro w hw
    have hy : 0 < w.2.2 := hw.2
    rw [rpow_zero,div_one,rpow_one]
    exact (mul_le_of_le_one_left (le_min zero_le_one hy.le) (min_le_left 1 H.c)).trans
      (min_le_right _ _)
  majorant := by
    intro w hw
    have hy : 0 < w.2.2 := hw.2
    rw [rpow_one,neg_zero,rpow_zero]
    change w.2.2 ≤ _
    exact (by linarith : w.2.2 ≤ 1+w.2.2+1).trans
      (le_mul_of_one_le_left (by positivity) H.one_le_C)
  derivatives := by
    filter_upwards [ae_restrict_mem (domain_measurable H.model)] with w hw
    have hy : 0 < w.2.2 := hw.2
    simp only [sections,mul_zero,abs_zero,mul_inv_cancel₀ hy.ne',abs_one,rpow_zero]
    exact ⟨H.Cpos.le,by linarith [H.one_le_C],by linarith [H.one_le_C],
      by linarith [H.one_le_C]⟩

end HestonData

/-- The Feller index is the infimum of the pointwise ratios with
all three parameters evaluated at the same time. -/
theorem heston_calibrated_weak_existence (H : HestonData) (A : Target H.model)
    (hi : 1 < H.index) (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : PositiveInitial μ H.index) :
    Nonempty (Solution A μ (2*H.index/(H.index+1))) := by
  simpa only [gStar,add_zero,max_self] using
    positive_factor_calibrated_weak_existence A (H.profile hi) μ hμ

end
end LSV.Interval.Corollaries
