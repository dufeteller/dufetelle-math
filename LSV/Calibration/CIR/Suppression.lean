/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ContinuousPartition

/-!
# Local domination with arbitrary inverse powers of the vanishing weight
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice)

def scale (y : ℝ) := S.τ*S.mode.w y

theorem scale_pos {y : ℝ} (hy : 0 < y) : 0 < S.scale y :=
  mul_pos S.thermal (S.mode.bounds hy).1

theorem suppress {ξ δ : ℝ} (hd : 0 < δ) (hg : ξ+δ ≤ S.psi) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    S.raw S.psi y/(S.scale y)^n ≤ (n.factorial:ℝ)/δ^n * S.raw ξ y := by
  have hp := S.scale_pos hy
  have he : exp (δ/S.scale y)*S.raw S.psi y ≤ S.raw ξ y := by
    rw [raw,raw,mul_left_comm,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    change δ/S.scale y + (S.F y-S.psi)/S.scale y ≤ (S.F y-ξ)/S.scale y
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hf := pow_div_factorial_le_exp (δ/S.scale y) (by positivity) n
  have hh := (mul_le_mul_of_nonneg_right hf (S.raw_pos S.psi hy).le).trans he
  rw [div_pow] at hh
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp at hh ⊢
  exact hh

end Slice

namespace Variation
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {S : X → Slice} {x : X} (H : Variation S x)
include H

theorem inverse_envelope (n : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ray ∧ ∀ᶠ z in 𝓝 x, ∀ y > 0,
      (1+y) * ((S z).raw (S z).psi y / ((S z).scale y)^n) ≤ B y := by
  obtain ⟨ξ,hξ,he⟩ := smaller (S x).admissible
  obtain ⟨v,hv,hv'⟩ := exists_between he
  let δ := v-ξ
  have hd : 0 < δ := sub_pos.mpr hv
  obtain ⟨A,a,hA,ha,h⟩ := H.envelope (q := fun _ => ξ) continuousAt_const hξ
  let c := (n.factorial:ℝ)/δ^n
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨_,((gamma_linear (S x).shape ha).const_mul A).const_mul c,?_⟩
  filter_upwards [h,H.psi.eventually (lt_mem_nhds hv')] with z hz h' y hy
  have hh := (S z).suppress hd (show ξ+δ ≤ (S z).psi by unfold δ; linarith) n hy
  exact (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (hz y hy) hc)) (by positivity : 0 ≤ 1+y)).trans_eq (by unfold c; ring)

theorem inverse_integrable (n : ℕ) : Integrable
    (fun y => (1+y) * ((S x).raw (S x).psi y / ((S x).scale y)^n)) ray := by
  obtain ⟨B,hB,h⟩ := H.inverse_envelope n
  have hm : Measurable (S x).scale := measurable_const.mul (S x).mode.measurable
  refine hB.mono' (((measurable_const.add measurable_id).mul
    (((S x).raw_measurable _).div (hm.pow_const n))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  have hp := (S x).scale_pos hy
  have hr := (S x).raw_pos (S x).psi hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact h.self_of_nhds y hy

end Variation
end
end LSV.Calibration.CIR
