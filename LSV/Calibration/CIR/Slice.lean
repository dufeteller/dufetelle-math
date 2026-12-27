/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Transition

/-!
# The two conditional log partitions in (4.4)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

inductive Mode where
  | weighted
  | plain
  deriving DecidableEq

def Mode.w : Mode → ℝ → ℝ
  | .weighted => fun y => y/(1+y)
  | .plain => fun _ => 1

theorem Mode.measurable (b : Mode) : Measurable b.w := by
  cases b <;> unfold w <;> fun_prop

theorem Mode.bounds (b : Mode) {y : ℝ} (hy : 0 < y) : b.w y ∈ Ioc 0 1 := by
  cases b
  · exact ⟨div_pos hy (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  exact ⟨one_pos,le_rfl⟩

/-- At fixed time, price and dual parameter, F = ζ·φ − U.
The local lower bound is needed only for the vanishing weight. -/
structure Slice where
  mode : Mode
  ν : ℝ
  τ : ℝ
  shape : 0 < ν
  thermal : 0 < τ
  F : ℝ → ℝ
  measurable : Measurable F
  continuous : ContinuousOn F (Ici 0)
  tail : ∃ K : ℝ, ∀ y > 0, F y ≤ K-y
  lower : mode = .weighted → ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧
    ∀ y ∈ Ioc (0:ℝ) 1, y^(1-α)-K*y ≤ F y - F 0

namespace Slice
variable (S : Slice) {ψ ξ : ℝ}

def domain : Set ℝ := {ψ | S.mode = .weighted → S.F 0 < ψ}

def exponent (ψ y : ℝ) := (S.F y - ψ)/(S.τ*S.mode.w y)
def raw (ψ y : ℝ) := y^(S.ν-1)*exp (S.exponent ψ y)
def kernel (ψ y : ℝ) := S.mode.w y * S.raw ψ y
def mass (ψ : ℝ) := ∫ y, S.kernel ψ y ∂ray

theorem raw_measurable (ψ : ℝ) : Measurable (S.raw ψ) := by
  have hm := S.measurable
  have hw := S.mode.measurable
  unfold raw exponent
  fun_prop

theorem kernel_measurable (ψ : ℝ) : Measurable (S.kernel ψ) :=
  S.mode.measurable.mul (S.raw_measurable ψ)

theorem raw_pos (ψ : ℝ) {y : ℝ} (hy : 0 < y) : 0 < S.raw ψ y := by unfold raw; positivity

theorem kernel_pos (ψ : ℝ) {y : ℝ} (hy : 0 < y) : 0 < S.kernel ψ y :=
  mul_pos (S.mode.bounds hy).1 (S.raw_pos ψ hy)

theorem exponent_weighted (h : S.mode = .weighted) (ψ : ℝ) {y : ℝ} (hy : 0 < y) :
    S.exponent ψ y = ((S.F y - ψ) + (S.F y - ψ)/y) / S.τ := by
  have := S.thermal
  rw [exponent,h,Mode.w]
  field_simp
  ring

theorem upper (hψ : ψ ∈ S.domain) :
    ∃ B : ℝ, ∀ y > 0, S.exponent ψ y ≤ (B-y)/S.τ := by
  obtain ⟨K,hK⟩ := S.tail
  by_cases h : S.mode = .weighted
  · have hs : S.F 0 < ψ := hψ h
    obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp
      ((S.continuous 0 self_mem_Ici).preimage_mem_nhdsWithin (gt_mem_nhds hs))
    refine ⟨K-ψ+|K-ψ|/r,fun y hy => ?_⟩
    rw [S.exponent_weighted h _ hy]
    apply div_le_div_of_nonneg_right _ S.thermal.le
    have hu : (S.F y - ψ)/y ≤ |K-ψ|/r := by
      rcases lt_or_ge y r with h₁|h₁
      · have hb : S.F y < ψ := he ⟨by simpa [Metric.mem_ball,abs_of_pos hy] using h₁,hy.le⟩
        exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le) hy.le).trans (by positivity)
      exact div_le_div₀ (abs_nonneg _) (by linarith [hK y hy,le_abs_self (K-ψ)]) hr h₁
    linarith [hK y hy]
  have hp : S.mode = .plain := by cases he : S.mode <;> simp_all
  refine ⟨K-ψ,fun y hy => ?_⟩
  rw [exponent,hp,Mode.w,mul_one]
  exact div_le_div_of_nonneg_right (by linarith [hK y hy]) S.thermal.le

theorem raw_integrable (hψ : ψ ∈ S.domain) : Integrable (S.raw ψ) ray := by
  obtain ⟨B,hB⟩ := S.upper hψ
  have hi := HestonPreparation.gamma_scaled_integrable _ _ S.shape (inv_pos.mpr S.thermal)
  refine (hi.const_mul (exp (B/S.τ))).mono' (S.raw_measurable ψ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (S.raw_pos ψ hy).le,raw,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (le_of_lt hy) _)
  rw [exp_le_exp]
  exact (hB y hy).trans_eq (by ring)

theorem kernel_integrable (hψ : ψ ∈ S.domain) : Integrable (S.kernel ψ) ray := by
  refine (S.raw_integrable hψ).mono' (S.kernel_measurable ψ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (S.kernel_pos ψ hy).le]
  exact mul_le_of_le_one_left (S.raw_pos ψ hy).le (S.mode.bounds hy).2

end Slice

end
end LSV.Calibration.CIR
