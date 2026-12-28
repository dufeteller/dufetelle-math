/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform lower bounds along compact perturbations of the identity -/

open Set
open scoped RealInnerProductSpace
set_option autoImplicit false
namespace LSV.Calibration.Comparison.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem upper (A : E →L[ℝ] E) (x : E) :
    ⟪A x, x⟫ ≤ ‖A‖ * ‖x‖^2 := by
  calc
    _ ≤ ‖A x‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

/-- Injectivity upgrades nonnegativity to a strict lower bound. -/
theorem coercive {A : E →L[ℝ] E}
    (hc : IsCompactOperator ⇑(A - 1))
    (hi : ∀ x, A x = 0 → x = 0)
    (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hp : ∀ x, 0 ≤ ⟪A x, x⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ ⟪A x, x⟫ := by
  have hn : ¬ Module.End.HasEigenvalue (A - 1).toLinearMap (-1 : ℝ) := by
    intro he
    obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have hh := hx.apply_eq_smul
    change A x - x = (-1 : ℝ) • x at hh
    rw [neg_one_smul, sub_eq_iff_eq_add, neg_add_cancel] at hh
    exact hx.2 (hi x hh)
  have hl := hc.antilipschitz_of_not_hasEigenvalue (by norm_num : (-1 : ℝ) ≠ 0) hn
  rw [neg_one_smul, sub_neg_eq_add, sub_add_cancel] at hl
  obtain ⟨k,hk,hb⟩ := antilipschitzWith_iff_exists_mul_le_norm.mp hl
  let m := ‖A‖ + 1
  have hm : 0 < m := by unfold m; positivity
  refine ⟨k^2/m, by positivity, fun x => ?_⟩
  have h := hp (m • x - A x)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hs (A x) x,
    real_inner_self_eq_norm_sq] at h
  have hq : ⟪A (A x), A x⟫ ≤ m * ‖A x‖^2 :=
    (upper A _).trans (mul_le_mul_of_nonneg_right (by unfold m; linarith) (sq_nonneg _))
  have hr : ‖A x‖^2 ≤ m * ⟪A x, x⟫ := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith only [h,hq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith only [hr, pow_le_pow_left₀ (mul_nonneg hk.le (norm_nonneg x)) (hb x) 2]

variable {S : Type*} [TopologicalSpace S] {A : S → E →L[ℝ] E}

private def margin (A : S → E →L[ℝ] E) (r : ℝ) : Set S :=
  {s | ∃ d : ℝ, r < d ∧ ∀ x, d * ‖x‖^2 ≤ ⟪A s x, x⟫}

private theorem margin_open (ha : Continuous A) (r : ℝ) :
    IsOpen (margin A r) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro s ⟨d,hd,h⟩
  refine ⟨{t | ‖A s - A t‖ < d-r}, ?_,
    isOpen_lt (continuous_const.sub ha).norm continuous_const, ?_⟩
  · intro t ht
    change ‖A s - A t‖ < d-r at ht
    refine ⟨d-‖A s - A t‖, by linarith, fun x => ?_⟩
    have hu := upper (A s - A t) x
    change ⟪A s x - A t x, x⟫ ≤ _ at hu
    rw [inner_sub_left] at hu
    linarith [h x]
  · change ‖A s - A s‖ < d-r
    simpa using sub_pos.mpr hd

/-- A norm-continuous symmetric family on a connected compact parameter
space stays uniformly positive if it starts nonnegative and has no kernel.
Only the perturbation of the identity is required to be compact. -/
theorem uniform [CompactSpace S] [PreconnectedSpace S]
    (ha : Continuous A) (hc : ∀ s, IsCompactOperator ⇑(A s - 1))
    (hi : ∀ s x, A s x = 0 → x = 0)
    (hs : ∀ s x y, ⟪A s x, y⟫ = ⟪x, A s y⟫)
    (s₀ : S) (hp : ∀ x, 0 ≤ ⟪A s₀ x, x⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ s x, c * ‖x‖^2 ≤ ⟪A s x, x⟫ := by
  have he : margin A 0 = ⋂ x : E, {s | 0 ≤ ⟪A s x, x⟫} := by
    ext s
    rw [mem_iInter]
    constructor
    · rintro ⟨d,hd,h⟩ x
      exact (mul_nonneg hd.le (sq_nonneg _)).trans (h x)
    · exact fun h => coercive (hc s) (hi s) (hs s) h
  have hclosed : IsClosed (margin A 0) := by
    rw [he]
    exact isClosed_iInter fun x => isClosed_le continuous_const
      ((ha.clm_apply continuous_const).inner continuous_const)
  have hall : margin A 0 = univ := by
    apply (isClopen_iff.mp ⟨hclosed, margin_open ha 0⟩).resolve_left
    exact Set.nonempty_iff_ne_empty.mp ⟨s₀,coercive (hc s₀) (hi s₀) (hs s₀) hp⟩
  let U := fun r : Set.Ioi (0 : ℝ) => margin A r.val
  have hv : univ ⊆ ⋃ r, U r := by
    intro s _
    have h : s ∈ margin A 0 := by rw [hall]; exact mem_univ _
    obtain ⟨d,hd,h⟩ := h
    exact mem_iUnion.mpr ⟨⟨d/2, by change 0 < d/2; linarith⟩, d, by dsimp; linarith, h⟩
  have hd : Directed (fun u v => u ⊆ v) U := by
    intro r t
    refine ⟨min r t, ?_, ?_⟩
    · rintro s ⟨d,h,g⟩
      exact ⟨d, lt_of_le_of_lt (min_le_left r.val t.val) h,g⟩
    · rintro s ⟨d,h,g⟩
      exact ⟨d, lt_of_le_of_lt (min_le_right r.val t.val) h,g⟩
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover U (fun _ => margin_open ha _) hv hd
  refine ⟨r.val,r.property,fun s x => ?_⟩
  obtain ⟨d,h,g⟩ := hr (mem_univ s)
  exact (mul_le_mul_of_nonneg_right h.le (sq_nonneg _)).trans (g x)

/-- Average coercive reference forms and tolerate an error in the
operator norm. The perturbed flux need not itself be symmetric. -/
theorem mixture_stability {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {B : Ω → E →L[ℝ] E} {C : E →L[ℝ] E} {c ε : ℝ}
    (hb : ∀ i x, c * ‖x‖^2 ≤ ⟪B i x, x⟫)
    (hint : ∀ x, MeasureTheory.Integrable (fun i => ⟪B i x, x⟫) μ)
    (hC : ∀ x, ⟪C x, x⟫ = ∫ i, ⟪B i x, x⟫ ∂μ)
    {D : E →L[ℝ] E} (hd : ‖C-D‖ ≤ ε) (x : E) :
    (c-ε) * ‖x‖^2 ≤ ⟪D x, x⟫ := by
  have h := MeasureTheory.integral_mono
    (MeasureTheory.integrable_const (μ := μ) (c * ‖x‖^2)) (hint x) (fun i => hb i x)
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, ← hC] at h
  have hu := (upper (C-D) x).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  change ⟪C x - D x, x⟫ ≤ _ at hu
  rw [inner_sub_left] at hu
  linarith

end LSV.Calibration.Comparison.Fredholm
