/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Growth

/-!
# A locally uniform integrable envelope for every polynomial growth order
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem Mode.radius_small (m : Mode) {y : ℝ} (hy : 0 < y) (hs : y ≤ 1) :
    m.radius y ≤ 2*(m.w y)⁻¹ := by
  have hw := (m.bounds hy).1
  have hi := one_le_inv₀ hw |>.mpr (m.bounds hy).2
  exact max_le (by linarith) (by linarith)

theorem Mode.radius_large (m : Mode) {y : ℝ} (hy : 1 ≤ y) : m.radius y ≤ 2*y := by
  refine max_le (by linarith) ?_
  cases m with
  | plain => simp only [w,inv_one]; linarith
  | weighted =>
    rw [w,inv_div,div_le_iff₀ (by linarith : 0 < y)]
    nlinarith

namespace Variation
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {S : X → Slice} {x : X} (H : Variation S x)
include H

theorem large_envelope (n : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ray ∧ ∀ᶠ z in 𝓝 x, ∀ y > 0,
      (S z).raw (S z).psi y * (2*y)^n ≤ B y := by
  obtain ⟨A,a,hA,ha,h⟩ := H.envelope H.psi (S x).admissible
  have hp := (S x).shape
  have hi := (HestonPreparation.gamma_scaled_integrable _ _
    (show 0 < (S x).ν+n by positivity) ha).const_mul (A*2^n)
  refine ⟨_,hi,?_⟩
  filter_upwards [h] with z hz y hy
  refine (mul_le_mul_of_nonneg_right (hz y hy) (by positivity : 0 ≤ (2*y)^n)).trans_eq ?_
  rw [mul_pow,← rpow_natCast y,show (S x).ν + n - 1 = ((S x).ν-1)+(n:ℝ) by ring,rpow_add hy]
  ring

theorem small_envelope (n : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ray ∧ ∀ᶠ z in 𝓝 x, ∀ y > 0,
      (S z).raw (S z).psi y * (2*((S z).mode.w y)⁻¹)^n ≤ B y := by
  obtain ⟨B,hB,h⟩ := H.inverse_envelope n
  let T := (S x).τ+1
  have ht := (S x).thermal
  have hT : 0 < T := by unfold T; positivity
  refine ⟨_,hB.mul_const ((2*T)^n),?_⟩
  filter_upwards [h,H.thermal.eventually (gt_mem_nhds (lt_add_one (S x).τ))]
    with z hz h' y hy
  have hp := (S z).scale_pos hy
  have hr := (S z).raw_pos (S z).psi hy
  have hw := ((S z).mode.bounds hy).1
  have hu := (S z).thermal
  have he : 2*((S z).mode.w y)⁻¹ = (2*(S z).τ)/(S z).scale y := by
    unfold Slice.scale
    field_simp
  rw [he,div_pow,← mul_div_assoc, mul_div_right_comm]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by change (S z).τ < T at h'; linarith) n)
    (by positivity) ?_
  · exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1+y)).trans (hz y hy)
  exact (by positivity : 0 ≤ (1+y) * ((S z).raw (S z).psi y / ((S z).scale y)^n)).trans (hz y hy)

theorem polynomial_envelope (n : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ray ∧ ∀ᶠ z in 𝓝 x, ∀ y > 0,
      (S z).u y * (S z).mode.radius y^n ≤ B y := by
  obtain ⟨B,hB,hb⟩ := H.large_envelope n
  obtain ⟨A,hA,ha⟩ := H.small_envelope n
  refine ⟨_,hA.add hB,?_⟩
  filter_upwards [ha,hb] with z hz hz' y hy
  have hu := (S z).u_pos hy
  have hr := (S z).raw_pos (S z).psi hy
  have hw := ((S z).mode.bounds hy).1
  have hn := zero_le_one.trans ((S z).mode.radius_one hy)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hr.le (S z).L_le_one) (pow_nonneg hn n)).trans ?_
  rcases le_total y 1 with h|h
  · exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn
      ((S z).mode.radius_small hy h) _) hr.le).trans (hz y hy)).trans
      (le_add_of_nonneg_right ((by positivity : 0 ≤ (S z).raw (S z).psi y*(2*y)^n).trans (hz' y hy)))
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn
    ((S z).mode.radius_large h) _) hr.le).trans (hz' y hy)).trans
    (le_add_of_nonneg_left ((by positivity :
      0 ≤ (S z).raw (S z).psi y*(2*((S z).mode.w y)⁻¹)^n).trans (hz y hy)))

end Variation

theorem Mode.Growth.integrable {ι : Type} [Fintype ι] {A : Stage ι}
    (w : Inputs ι) {f : ℝ → ℝ} (h : A.U.mode.Growth f) :
    Integrable (fun y => (A.slice w).u y * f y) ray := by
  obtain ⟨n,C,hC,hg⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := (A.variation w).polynomial_envelope n
  refine (hB.const_mul C).mono' ((A.slice w).measurable_u.mul
    h.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul,Real.norm_of_nonneg ((A.slice w).u_pos hy).le]
  exact (mul_le_mul_of_nonneg_left (hg y hy) ((A.slice w).u_pos hy).le).trans
    ((mul_left_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (hb.self_of_nhds y hy) hC.le))

end
end LSV.Calibration.CIR
