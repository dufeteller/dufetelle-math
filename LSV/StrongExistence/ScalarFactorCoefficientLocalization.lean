/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Compact localization of scalar coefficients. The drift is only
measurable. Two-sided control and spatial Lipschitz regularity of the
diffusion are retained by clamping the state. -/

open MeasureTheory Set
set_option autoImplicit false

namespace LSV

/-- On a compact factor interval the coefficients admit a globally
bounded elliptic extension. The Borel set of usable times permits
the same construction with representatives specified almost everywhere. -/
theorem exists_localized_scalar_factor_coefficients
    (J : Set ℝ) (hJ : MeasurableSet J) (l r : ℝ) (hlr : l ≤ r)
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (a A B K : ℝ) (ha : 0 < a) (haA : a ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hBound : ∀ t ∈ J, ∀ x ∈ Icc l r, a ≤ σ (t,x) ∧ σ (t,x) ≤ A ∧ |b (t,x)| ≤ B)
    (hLip : ∀ t ∈ J, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |σ (t,x)-σ (t,y)| ≤ K*|x-y|) :
    ∃ σ' b' : ℝ × ℝ → ℝ, Measurable σ' ∧ Measurable b' ∧
      (∀ t x, (σ' (t,x))^2 ∈ Icc (a^2) (A^2) ∧ |b' (t,x)| ≤ B) ∧
      (∀ t x y, |σ' (t,x)-σ' (t,y)| ≤ K*|x-y|) ∧
      (∀ t ∈ J, ∀ x ∈ Icc l r, σ' (t,x) = σ (t,x) ∧ b' (t,x) = b (t,x)) := by
  classical
  let c := fun x : ℝ => max l (min x r)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcx (x : ℝ) : c x ∈ Icc l r := ⟨le_max_left _ _,max_le hlr (min_le_right _ _)⟩
  have hc₀ (x : ℝ) (hx : x ∈ Icc l r) : c x = x := by
    dsimp only [c]
    rw [min_eq_left hx.2,max_eq_right hx.1]
  have hcLip (x y : ℝ) : |c x-c y| ≤ |x-y| := by
    have h₁ := abs_min_sub_min_le_max x r y r
    have h₂ := abs_max_sub_max_le_max l (min x r) l (min y r)
    simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] at h₁
    simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (min x r-min y r))] at h₂
    exact h₂.trans h₁
  let σ' := fun w : ℝ × ℝ => if w.1 ∈ J then σ (w.1,c w.2) else a
  let b' := fun w : ℝ × ℝ => if w.1 ∈ J then b (w.1,c w.2) else 0
  have hm : Measurable (fun w : ℝ × ℝ => (w.1,c w.2)) :=
    measurable_fst.prodMk (hc.measurable.comp measurable_snd)
  refine ⟨σ',b',(hσ.comp hm).ite (measurable_fst hJ) measurable_const,
    (hb.comp hm).ite (measurable_fst hJ) measurable_const,?_,?_,?_⟩
  · intro t x
    by_cases ht : t ∈ J
    · obtain ⟨h₁,h₂,h₃⟩ := hBound t ht (c x) (hcx x)
      simp only [σ',b',if_pos ht]
      exact ⟨⟨pow_le_pow_left₀ ha.le h₁ 2,pow_le_pow_left₀ (ha.le.trans h₁) h₂ 2⟩,h₃⟩
    · simpa only [σ',b',if_neg ht,abs_zero] using
        And.intro (show a^2 ∈ Icc (a^2) (A^2) from ⟨le_rfl,pow_le_pow_left₀ ha.le haA 2⟩) hB
  · intro t x y
    by_cases ht : t ∈ J
    · simp only [σ',if_pos ht]
      exact (hLip t ht _ (hcx x) _ (hcx y)).trans (mul_le_mul_of_nonneg_left (hcLip x y) hK)
    · simpa only [σ',if_neg ht,sub_self,abs_zero] using mul_nonneg hK (abs_nonneg (x-y))
  · intro t ht x hx
    simp only [σ',b',if_pos ht,hc₀ x hx, and_self]

end LSV
