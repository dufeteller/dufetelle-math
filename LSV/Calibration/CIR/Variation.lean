/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Optimality

/-!
# Locally uniform domination above the moving threshold
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- Variation of time, price and the dual vector at positive times.
The local bound near the edge is stated independently of the unknown root. -/
structure Variation {X : Type*} [TopologicalSpace X] (S : X → Slice) (x : X) : Prop where
  shape : ∀ z, (S z).ν = (S x).ν
  mode : ∀ z, (S z).mode = (S x).mode
  thermal : ContinuousAt (fun z => (S z).τ) x
  sections : ∀ y > 0, ContinuousAt (fun z => (S z).F y) x
  tail : ∃ K : ℝ, ∀ᶠ z in 𝓝 x, ∀ y > 0, (S z).F y ≤ K-y
  edge : (S x).mode = .weighted → ∀ ψ > (S x).F 0,
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ Ico (0:ℝ) r, (S z).F y < ψ

namespace Variation
variable {X : Type*} [TopologicalSpace X] {S : X → Slice} {x : X} (H : Variation S x)
  {q : X → ℝ}

theorem smaller {T : Slice} {ψ : ℝ} (h : ψ ∈ T.domain) :
    ∃ ξ ∈ T.domain, ξ < ψ := by
  by_cases hw : T.mode = .weighted
  · obtain ⟨ξ,ha,hb⟩ := exists_between (h hw)
    exact ⟨ξ,fun _ => ha,hb⟩
  exact ⟨ψ-1,fun h => (hw h).elim,by linarith⟩

include H

theorem uniform_edge {ξ : ℝ} (h : ξ ∈ (S x).domain) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 x, (S z).mode = .weighted →
      ∀ y ∈ Ico (0:ℝ) r, (S z).F y < ξ := by
  by_cases hw : (S x).mode = .weighted
  · obtain ⟨r,hr,he⟩ := H.edge hw ξ (h hw)
    exact ⟨r,hr,he.mono fun _ hz _ => hz⟩
  exact ⟨1,one_pos,Eventually.of_forall fun z he => (hw ((H.mode z).symm.trans he)).elim⟩

theorem domain_eventually (hq : ContinuousAt q x) (h : q x ∈ (S x).domain) :
    ∀ᶠ z in 𝓝 x, q z ∈ (S z).domain := by
  obtain ⟨ξ,hξ,he⟩ := smaller h
  obtain ⟨r,hr,hr'⟩ := H.uniform_edge hξ
  filter_upwards [hr',hq.eventually (lt_mem_nhds he)] with z hz hq hw
  exact (hz hw 0 ⟨le_rfl,hr⟩).trans hq

theorem envelope (hq : ContinuousAt q x) (h : q x ∈ (S x).domain) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ᶠ z in 𝓝 x, ∀ y > 0,
      (S z).raw (q z) y ≤ A * (y^((S x).ν-1) * exp (-(a*y))) := by
  obtain ⟨ξ,hξ,he⟩ := smaller h
  obtain ⟨r,hr,hr'⟩ := H.uniform_edge hξ
  obtain ⟨K,hK⟩ := H.tail
  let B := |K-ξ| + |K-ξ|/r
  have hb : 0 ≤ B := by unfold B; positivity
  have ht := (S x).thermal
  refine ⟨exp (B / ((S x).τ/2)),(2*(S x).τ)⁻¹,exp_pos _,by positivity,?_⟩
  filter_upwards [hr',hq.eventually (lt_mem_nhds he),hK,
    H.thermal.eventually (lt_mem_nhds (half_lt_self ht)),
    H.thermal.eventually (gt_mem_nhds (show (S x).τ < 2*(S x).τ by linarith))]
    with z hz hq' hk hu hv y hy
  have ht' := (S z).thermal
  have he' : (S z).exponent (q z) y ≤ (B-y)/(S z).τ := by
    have h₀ : (S z).F y - q z ≤ |K-ξ|-y := by linarith [hk y hy,le_abs_self (K-ξ)]
    cases hw : (S z).mode with
    | plain =>
      rw [Slice.exponent,hw,Mode.w,mul_one]
      apply div_le_div_of_nonneg_right _ ht'.le
      unfold B
      linarith [div_nonneg (abs_nonneg (K-ξ)) hr.le]
    | weighted =>
      rw [Slice.exponent_weighted _ hw _ hy]
      apply div_le_div_of_nonneg_right _ ht'.le
      have hh : ((S z).F y - q z)/y ≤ |K-ξ|/r := by
        rcases lt_or_ge y r with h₁|h₁
        · exact (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr ((hz hw y ⟨hy.le,h₁⟩).trans hq').le) hy.le).trans (by positivity)
        exact div_le_div₀ (abs_nonneg _) (by linarith) hr h₁
      unfold B
      linarith
  rw [Slice.raw,H.shape,mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hy.le _)
  rw [exp_le_exp]
  refine he'.trans ?_
  rw [sub_div,inv_mul_eq_div,← sub_eq_add_neg]
  exact sub_le_sub (div_le_div_of_nonneg_left hb (by positivity) (le_of_lt hu))
    (div_le_div_of_nonneg_left hy.le ht' (le_of_lt hv))

theorem raw_limit (hq : ContinuousAt q x) (y : ℝ) (hy : 0 < y) :
    Tendsto (fun z => (S z).raw (q z) y) (𝓝 x) (𝓝 ((S x).raw (q x) y)) := by
  have ht := ((H.sections y hy).sub hq).div (H.thermal.mul
    (continuousAt_const (y := (S x).mode.w y))) (mul_pos (S x).thermal ((S x).mode.bounds hy).1).ne'
  simp only [Slice.raw,Slice.exponent,H.shape,H.mode]
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ht.tendsto)

end Variation

end
end LSV.Calibration.CIR
