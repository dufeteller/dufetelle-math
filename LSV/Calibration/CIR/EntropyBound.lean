/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EntropyPoint

/-!
# Integrated absolute entropy bound and absorption of the weighted inverse moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

def absoluteEntropy := A.avg w (fun y => |A.logRatio w y|)

theorem absoluteEntropy_nonneg : 0 ≤ A.absoluteEntropy w :=
  A.avg_nonneg w fun _ _ => abs_nonneg _

variable (hp : B.Polynomial)
include hp

theorem absolute_bound {α δ : ℝ} (hα : 0 < α) (ha : α < A.P.ν) (hd : 0 < δ) :
    A.absoluteEntropy w ≤
      (A.P.ν + A.dissipationScale w B + logCost A.P.ν α δ - log (A.slice w).L) +
        δ*(A.slice w).moment (-α) + A.M w + tailMass A.P.ν := by
  let S := A.slice w
  let c := A.P.ν + A.dissipationScale w B + logCost A.P.ν α δ - log S.L
  have hc : 0 ≤ c := by
    have := A.P.positive
    have hh := A.scale_nonneg w B
    have hn := log_nonpos S.L_pos.le S.L_le_one
    exact sub_nonneg.mpr (hn.trans (by unfold logCost; positivity))
  have hi := S.integrable.mul_const c
  have hj := (S.power_integrable (p := -α) (show 0 < A.P.ν + -α by linarith)).const_mul δ
  have hk := A.M_integrable w
  have hl := tail_integrable A.P.positive
  have he : A.absoluteEntropy w ≤ ∫ y, S.u y*c + δ*(y^(-α)*S.u y) +
      (A.slice w).u y*y + tail A.P.ν y ∂ray := by
    refine integral_mono_ae ((A.logRatio_growth w B hp).abs.integrable w)
      (((hi.add hj).add hk).add hl) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    have hu := S.u_pos hy
    change S.u y*|A.logRatio w y| ≤ S.u y*c + δ*(y^(-α)*S.u y) + S.u y*y + _
    rcases le_total 0 (A.logRatio w y) with h|h
    · rw [abs_of_nonneg h]
      have h₁ : A.logRatio w y ≤ c + δ*y^(-α) := A.log_upper w B hp hα hd hy
      linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,mul_pos hu hy,tail_nonneg A.P.ν hy]
    rw [abs_of_nonpos h]
    refine (A.log_lower w hy).trans ?_
    change S.u y*y + _ ≤ _
    exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl
  rw [integral_add ((hi.fun_add hj).fun_add hk) hl,integral_add (hi.fun_add hj) hk,
    integral_add hi hj,integral_const_mul,integral_mul_const,S.probability,one_mul] at he
  exact he

theorem entropy_abs : |A.entropy w| ≤ A.absoluteEntropy w := by
  have hh := A.logRatio_growth w B hp
  refine (abs_integral_le_integral_abs ..).trans ?_
  refine integral_mono_ae ((Mode.Growth.weight.mul hh).integrable w).abs
    (hh.abs.integrable w) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [abs_mul,abs_of_pos ((A.slice w).u_pos hy),abs_mul,abs_of_pos (A.U.mode.bounds hy).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (A.U.mode.bounds hy).2)
    ((A.slice w).u_pos hy).le

theorem weighted_entropy (hw : A.U.mode = .weighted) {α b ε : ℝ}
    (hα : 0 < α) (ha : α < A.P.ν) (hb : 0 < b) (hε : 0 < ε) :
    A.absoluteEntropy w ≤ A.P.ν + A.dissipationScale w B + A.M w + tailMass A.P.ν +
      logCost A.P.ν α (ε/2) + logCost 1 α (ε/2/2^α) + ε*(A.slice w).total α b := by
  let S := A.slice w
  have hi := S.radial ha hb
  have hl := S.inverse_cost hw hα hi.1
  have he := slow_log one_pos hα (show 0 < ε/2/2^α by positivity) S.L_pos
  rw [rpow_neg S.L_pos.le,← inv_rpow S.L_pos.le] at he
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ε/2/2^α)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hh
  have hm : 0 ≤ S.moment b := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy =>
      mul_nonneg (rpow_nonneg (le_of_lt hy) b) (S.u_pos hy).le)
  have hc : S.moment (-α) ≤ S.total α b := by rw [hi.2]; linarith
  have hu := A.absolute_bound w B hp hα ha (half_pos hε)
  unfold S at *
  linarith only [he,hh,mul_le_mul_of_nonneg_left hc (half_pos hε).le,hu]

end Stage

end
end LSV.Calibration.CIR
