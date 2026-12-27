/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Partition

/-!
# Weighted Gibbs probability and the competitor entropy in Section 4.2
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice) {ψ ξ : ℝ}

def psi := Classical.choose S.root
def L := (∫ y, S.raw S.psi y ∂ray)⁻¹
def u (y : ℝ) := S.L * S.raw S.psi y

theorem admissible : S.psi ∈ S.domain := (Classical.choose_spec S.root).1.1

theorem normalized : (∫ y, S.kernel S.psi y ∂ray) = 1 := (Classical.choose_spec S.root).1.2

theorem psi_unique (hψ : ψ ∈ S.domain) (he : S.mass ψ = 1) : ψ = S.psi :=
  (Classical.choose_spec S.root).2 _ ⟨hψ,he⟩

theorem L_pos : 0 < S.L := inv_pos.mpr
  (positive_integral (S.raw_integrable S.admissible) (fun _ hy => S.raw_pos _ hy))

theorem u_pos {y : ℝ} (hy : 0 < y) : 0 < S.u y := mul_pos S.L_pos (S.raw_pos _ hy)

theorem integrable : Integrable S.u ray := (S.raw_integrable S.admissible).const_mul _

theorem probability : (∫ y, S.u y ∂ray) = 1 := by
  unfold u L
  rw [integral_const_mul,inv_mul_cancel₀]
  exact (inv_pos.mp S.L_pos).ne'

def weight (p : ℝ → ℝ) := ∫ y, S.mode.w y * p y ∂ray

theorem weighted_integrable : Integrable (fun y => S.mode.w y * S.u y) ray := by
  refine ((S.kernel_integrable S.admissible).const_mul S.L).congr (ae_of_all _ fun y => ?_)
  unfold kernel u
  ring

theorem mean_weight : S.weight S.u = S.L := by
  have he : (fun y => S.mode.w y * S.u y) = fun y => S.L * S.kernel S.psi y := by
    funext y
    unfold kernel u
    ring
  rw [weight,he,integral_const_mul,S.normalized,mul_one]

theorem L_le_one : S.L ≤ 1 := by
  rw [← S.mean_weight,← S.probability]
  apply integral_mono_ae S.weighted_integrable S.integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_le_of_le_one_left (S.u_pos hy).le (S.mode.bounds hy).2

/-- Write the reward as a single integrand so cancellations at the ends
are legitimate even when the two terms are not separately integrable. -/
def reward (p : ℝ → ℝ) (y : ℝ) :=
  p y * (S.F y - S.τ*S.mode.w y * log (p y / (S.weight p * y^(S.ν-1))))

def value (p : ℝ → ℝ) := ∫ y, S.reward p y ∂ray

structure Competitor (p : ℝ → ℝ) : Prop where
  nonnegative : ∀ᵐ y ∂ray, 0 ≤ p y
  integrable : Integrable p ray
  mass : (∫ y, p y ∂ray) = 1
  finite : Integrable (S.reward p) ray

theorem attained_ae : S.reward S.u =ᵐ[ray] fun y => S.u y * S.psi := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  have hw := (S.mode.bounds hp).1
  have hL := S.L_pos
  have ht := S.thermal
  have he : S.u y / (S.weight S.u * y^(S.ν-1)) = exp (S.exponent S.psi y) := by
    rw [S.mean_weight,u,raw]
    field_simp
  rw [reward,he,log_exp,exponent,mul_div_cancel₀ _ (mul_pos ht hw).ne',sub_sub_cancel]

theorem competitor : S.Competitor S.u :=
  ⟨(ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => (S.u_pos hy).le),
    S.integrable,S.probability,(S.integrable.mul_const _).congr S.attained_ae.symm⟩

theorem attained : S.value S.u = S.psi := by
  rw [value,integral_congr_ae S.attained_ae,integral_mul_const,S.probability,one_mul]

variable {S} {p : ℝ → ℝ}

theorem Competitor.weighted (h : S.Competitor p) :
    Integrable (fun y => S.mode.w y * p y) ray := by
  apply h.integrable.mono' (S.mode.measurable.aestronglyMeasurable.mul
    h.integrable.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h.nonnegative] with y hy hp
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (S.mode.bounds hy).1.le hp)]
  exact mul_le_of_le_one_left hp (S.mode.bounds hy).2

theorem Competitor.weight_pos (h : S.Competitor p) : 0 < S.weight p := by
  have hn : ∀ᵐ y ∂ray, 0 ≤ S.mode.w y * p y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,h.nonnegative] with y hy hp
    exact mul_nonneg (S.mode.bounds hy).1.le hp
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn h.weighted).mp he.symm
  have hp : p =ᵐ[ray] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hz] with y hy he
    exact (mul_eq_zero.mp he).resolve_left (S.mode.bounds hy).1.ne'
  have := integral_eq_zero_of_ae hp
  linarith [h.mass]

end Slice

end
end LSV.Calibration.CIR
