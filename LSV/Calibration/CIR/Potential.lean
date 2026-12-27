/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Factor
import LSV.Calibration.CIR.Slice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Admissible temperatures, moments and potentials for both entropies
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- The properties of U used to normalize the fibres. Generator bounds
and uniform integrability at infinity are separate estimates. -/
structure Potential where
  mode : Mode
  U : ℝ → ℝ
  measurable : Measurable U
  continuous : ContinuousOn U (Ici 0)
  growth : ∀ y ≥ 0, 1+y ≤ U y
  edge : mode = .weighted → ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧
    ∀ y ∈ Ioc (0:ℝ) 1, y^(1-α)-K*y ≤ U 0 - U y

namespace Potential

theorem choose_exponents {ν b : ℝ} (hν : 0 < ν) (hb : 1 + 1/min ν 1 < b) :
    2 < b ∧ ∃ α j : ℝ, 0 < α ∧ α < min ν 1 ∧ 1 + 1/α < b ∧ 1 < j ∧
      j < b*α/(1+α) ∧ j*(1+1/α)/b < 1 := by
  have hn := lt_min hν one_pos
  have hb' : 2 < b := by linarith [(one_le_div hn).mpr (min_le_right ν 1)]
  have he : 1/(b-1) < min ν 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < b-1)]
    linarith [(div_lt_iff₀ hn).mp (show 1/min ν 1 < b-1 by linarith)]
  obtain ⟨α,hα,hα'⟩ := exists_between he
  have ha := (one_div_pos.mpr (by linarith : 0 < b-1)).trans hα
  have hu : 1+1/α < b := by
    rw [div_lt_iff₀ (by linarith : 0 < b-1)] at hα
    linarith [(div_lt_iff₀ ha).mpr (show 1 < (b-1)*α by linarith)]
  have hj : 1 < b*α/(1+α) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ ha).mp (show 1/α < b-1 by linarith)]
  obtain ⟨j,hj,hj'⟩ := exists_between hj
  refine ⟨hb',α,j,ha,hα',hu,hj,hj',?_⟩
  rw [lt_div_iff₀ (by positivity : 0 < 1+α)] at hj'
  have : 0 < b := by linarith
  field_simp
  linarith

def weighted {α b : ℝ} (hα : 0 < α) (ha : α < 1) (hb : 2 ≤ b) : Potential where
  mode := .weighted
  U y := 2+(1+y)^b-y^(1-α)
  measurable := by fun_prop
  continuous := by
    have hc : Continuous (fun y : ℝ => y^(1-α)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by linarith))
    exact (continuous_const.add ((continuous_const.add continuous_id).rpow_const
      (fun _ => Or.inr (by linarith)))).sub hc |>.continuousOn
  growth := by
    intro y hy
    have hu : y^(1-α) ≤ 1+y := by
      rcases le_total y 1 with h|h
      · exact (Real.rpow_le_one hy h (by linarith)).trans (by linarith)
      exact (Real.rpow_le_self_of_one_le h (by linarith)).trans (by linarith)
    have hv := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+y by linarith) hb
    rw [Real.rpow_two] at hv
    nlinarith
  edge := by
    intro _
    have hb' : 1 ≤ b := by linarith
    refine ⟨α,(2:ℝ)^b,hα,by positivity,fun y hy => ?_⟩
    have h := (convexOn_rpow hb').2 (show (1:ℝ) ∈ Ici 0 by norm_num)
      (show (2:ℝ) ∈ Ici 0 by norm_num) (sub_nonneg.mpr hy.2) hy.1.le (sub_add_cancel _ _)
    simp only [smul_eq_mul,one_rpow,mul_one,show 1-y+y*2=1+y by ring] at h
    rw [add_zero,one_rpow,Real.zero_rpow (by linarith : 1-α ≠ 0)]
    linarith [hy.1]

def plain (U : ℝ → ℝ) (hm : Measurable U) (hc : ContinuousOn U (Ici 0))
    (hl : ∀ y ≥ 0, 1+y ≤ U y) : Potential :=
  ⟨.plain,U,hm,hc,hl,fun h => by contradiction⟩

end Potential

end
end LSV.Calibration.CIR
