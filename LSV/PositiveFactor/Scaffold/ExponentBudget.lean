/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Tactic

/-! Exponent arithmetic for the book's M2–M5, without inverse order 2. -/
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold

/-- A common strict margin for the first inverse moment and conditional weights. -/
theorem common_exponent (ν γ ω : ℝ) (hγ : 0 ≤ γ) (hω : 0 ≤ ω)
    (hν : max 1 (γ+ω) < ν) :
    ∃ h : ℝ, 1 < h ∧ h < ν ∧ h*(γ+ω) < ν := by
  let g : ℝ := max 1 (γ+ω)
  have hg : 1 ≤ g := le_max_left _ _
  have hgpos : 0 < g := by linarith
  have hgw : γ+ω ≤ g := le_max_right _ _
  have hdiv : 1 < ν/g := (lt_div_iff₀ hgpos).2 (by simpa only [one_mul] using hν)
  let h := (1+ν/g)/2
  have hh : 1 < h := by dsimp [h]; linarith
  have heq : h*g=(g+ν)/2 := by dsimp [h]; field_simp [hgpos.ne'] <;> ring
  have hhg : h*g < ν := by rw [heq]; linarith
  have hh₁ : h*1 ≤ h*g := mul_le_mul_of_nonneg_left hg (by linarith)
  have hh₂ : h*(γ+ω) ≤ h*g := mul_le_mul_of_nonneg_left hgw (by linarith)
  have hhν : h < ν := by simpa using (hh₁.trans_lt hhg)
  exact ⟨h,hh,hhν,hh₂.trans_lt hhg⟩

/-- Reciprocal Hölder weights, including γ=0 or ω=0. -/
theorem holder_midpoint (ν γ ω h : ℝ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hω : 0 ≤ ω) (hh : 0 < h) (hgap : h*(γ+ω) < ν) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ω*h*(1/t) < ν ∧ γ*h*(1/(1-t)) < ν := by
  let t := (ω*h/ν + 1-γ*h/ν)/2
  have hsum : ω*h/ν + γ*h/ν < 1 := by
    rw [← add_div]
    apply (div_lt_iff₀ hν).2
    nlinarith only [hgap]
  have h₀ : 0 ≤ ω*h/ν := by positivity
  have h₁ : 0 ≤ γ*h/ν := by positivity
  have hl : ω*h/ν < t := by dsimp [t]; linarith
  have hu : t < 1-γ*h/ν := by dsimp [t]; linarith
  have ht : 0 < t := h₀.trans_lt hl
  have ht1 : t < 1 := by linarith
  have hL : ω*h < t*ν := (div_lt_iff₀ hν).1 hl
  have hU : γ*h < (1-t)*ν := (div_lt_iff₀ hν).1 (show γ*h/ν < 1-t by linarith)
  refine ⟨t,ht,ht1,?_,?_⟩
  · rw [mul_one_div]
    exact (div_lt_iff₀ ht).2 (by nlinarith only [hL])
  · rw [mul_one_div]
    exact (div_lt_iff₀ (sub_pos.mpr ht1)).2 (by nlinarith only [hU])

theorem defect_exponent (ν : ℝ) (hν : 1 < ν) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 1+α < ν := by
  let α := min 1 (ν-1)/2
  have hm : 0 < min 1 (ν-1) := lt_min (by norm_num) (by linarith)
  have h₁ := min_le_left (1:ℝ) (ν-1)
  have h₂ := min_le_right (1:ℝ) (ν-1)
  exact ⟨α,by dsimp [α]; linarith,by dsimp [α]; linarith,
    by dsimp [α]; linarith⟩

/-- Exact exponent equivalence in (14.5), not a restriction r < ν/2. -/
theorem sobolev_range_iff (ν g r : ℝ) (hν : 0 < ν) (hg : 0 < g)
    (hr : 1 < r) (hr₂ : r < 2) :
    r < 2*ν/(ν+g) ↔ (r/(2-r))*g < ν := by
  have hsum : 0 < ν+g := add_pos hν hg
  have hden : 0 < 2-r := sub_pos.mpr hr₂
  rw [lt_div_iff₀ hsum, div_mul_eq_mul_div, div_lt_iff₀ hden]
  constructor <;> intro h <;> nlinarith only [h]

/-- Jacobian term uses r, not 2β. -/
theorem root_exponents (ν g r : ℝ) (hg : 1 ≤ g) (hν : g < ν)
    (hr : 1 < r) (hreg : r < 2*ν/(ν+g)) :
    r < 2 ∧ r < r/(2-r) ∧ (r/(2-r))*g < ν ∧ r/(2-r) < ν := by
  have hν0 : 0 < ν := by linarith
  have hg0 : 0 < g := by linarith
  have hsum : 0 < ν+g := add_pos hν0 hg0
  have hb : r*(ν+g) < 2*ν := (lt_div_iff₀ hsum).1 hreg
  have hbound : 2*ν/(ν+g) < 2 := (div_lt_iff₀ hsum).2 (by linarith)
  have hr₂ := hreg.trans hbound
  have hrβ : r < r/(2-r) := by
    apply (lt_div_iff₀ (sub_pos.mpr hr₂)).2
    nlinarith only [mul_pos (show 0 < r by linarith) (show 0 < r-1 by linarith)]
  have hβg := (sobolev_range_iff ν g r hν0 hg0 hr hr₂).1 hreg
  have hβ0 : 0 ≤ r/(2-r) := by positivity
  have hβle := mul_le_mul_of_nonneg_left hg hβ0
  have hβν : r/(2-r) < ν := by simpa using hβle.trans_lt hβg
  exact ⟨hr₂,hrβ,hβg,hβν⟩

end LSV.PositiveFactor.Scaffold
