/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Gibbs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Relative entropy identity and uniqueness in the two normalizations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice) {ψ ξ : ℝ}

def comparison (p : ℝ → ℝ) (y : ℝ) := S.weight p * S.raw S.psi y

/-- The compensator integrates to zero after weighting. This form has a
well-defined value when the competitor is zero. -/
def gap (p : ℝ → ℝ) (y : ℝ) :=
  S.τ*S.mode.w y * (p y * log (p y / S.comparison p y) - p y + S.comparison p y)

namespace Competitor
variable {S} {p : ℝ → ℝ} (h : S.Competitor p)
include h

theorem pointwise {y : ℝ} (hy : 0 < y) (hp : 0 ≤ p y) :
    0 ≤ S.gap p y ∧ (S.gap p y = 0 → p y = S.comparison p y) := by
  have hc : 0 < S.comparison p y := mul_pos h.weight_pos (S.raw_pos _ hy)
  by_cases he : p y = S.comparison p y
  · simp [gap,he,hc.ne']
  have hu := Real.self_sub_one_lt_mul_log (div_nonneg hp hc.le)
    ((div_eq_one_iff_eq hc.ne').not.mpr he)
  have ht := mul_lt_mul_of_pos_left hu hc
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hc.ne',← mul_assoc,mul_div_cancel₀ _ hc.ne'] at ht
  have hg : 0 < S.gap p y := mul_pos (mul_pos S.thermal (S.mode.bounds hy).1) (by linarith)
  exact ⟨hg.le,fun h0 => (hg.ne' h0).elim⟩

theorem identity : S.gap p =ᵐ[ray] fun y =>
    (p y * S.psi - S.reward p y) +
      S.τ*(S.weight p * S.kernel S.psi y - S.mode.w y * p y) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h.nonnegative] with y hy hp
  have hy' : 0 < y := hy
  rcases hp.eq_or_lt with he|he
  · simp only [gap,comparison,reward,← he,kernel,zero_mul,mul_zero]
    ring
  have hw := (S.mode.bounds hy').1
  have ht := S.thermal
  have hz : 0 < S.weight p * y^(S.ν-1) := mul_pos h.weight_pos (by positivity)
  have hu : p y / S.comparison p y = (p y / (S.weight p*y^(S.ν-1))) /
      exp (S.exponent S.psi y) := by
    rw [comparison,raw]
    ring
  rw [gap,hu,Real.log_div (div_pos he hz).ne' (exp_pos _).ne',Real.log_exp,reward,
    comparison,kernel,exponent]
  field_simp
  ring

theorem relative : Integrable (S.gap p) ray ∧ (∫ y, S.gap p y ∂ray) = S.psi - S.value p := by
  have hi : Integrable (fun y => p y * S.psi - S.reward p y) ray :=
    (h.integrable.mul_const S.psi).sub h.finite
  have hj : Integrable (fun y => S.weight p * S.kernel S.psi y - S.mode.w y * p y) ray :=
    ((S.kernel_integrable S.admissible).const_mul (S.weight p)).sub h.weighted
  refine ⟨(hi.fun_add (hj.const_mul _)).congr h.identity.symm,?_⟩
  rw [integral_congr_ae h.identity,integral_add hi (hj.const_mul _),integral_const_mul,
    integral_sub (h.integrable.mul_const _) h.finite,integral_mul_const,h.mass,one_mul,
    integral_sub ((S.kernel_integrable S.admissible).const_mul _) h.weighted,
    integral_const_mul,S.normalized,mul_one,show (∫ y, S.mode.w y * p y ∂ray) = S.weight p from rfl,
    sub_self,mul_zero,add_zero]
  rfl

theorem maximal : S.value p ≤ S.psi := by
  rw [← sub_nonneg,← h.relative.2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h.nonnegative] with y hy hp
  exact (h.pointwise hy hp).1

theorem unique (he : S.value p = S.psi) : p =ᵐ[ray] S.u := by
  have hn : ∀ᵐ y ∂ray, 0 ≤ S.gap p y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,h.nonnegative] with y hy hp
    exact (h.pointwise hy hp).1
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn h.relative.1).mp
    (h.relative.2.trans (sub_eq_zero.mpr he.symm))
  have hu : p =ᵐ[ray] S.comparison p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,h.nonnegative,hh] with y hy hp hz
    exact (h.pointwise hy hp).2 hz
  have hu' := integral_congr_ae hu
  unfold comparison at hu'
  rw [h.mass,integral_const_mul] at hu'
  have hl : S.weight p = S.L := eq_inv_of_mul_eq_one_left hu'.symm
  unfold comparison at hu
  rw [hl] at hu
  exact hu

end Competitor

theorem optimality :
    S.Competitor S.u ∧ S.value S.u = S.psi ∧
      ∀ p : ℝ → ℝ, S.Competitor p → S.value p ≤ S.psi ∧ (S.value p = S.psi → p =ᵐ[ray] S.u) :=
  ⟨S.competitor,S.attained,fun _ h => ⟨h.maximal,h.unique⟩⟩

end Slice

end
end LSV.Calibration.CIR
