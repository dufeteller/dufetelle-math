/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.OneFixingMarket
import Foundations.MeasureTheory.BarycentricWeights
import Mathlib.Tactic.FieldSimp

/-!
# Normalized put butterflies and local atoms

The slope difference of two adjacent put spreads is the grid hat.
A lateral column can be realized by two physical atoms with exactly the
same mass, first moment and prices at every strike outside the cell.
These are the local identities of V13, Theorem 54.1.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace DufetelleMath.MathematicalFinance

/-- Slope difference between the two adjacent normalized put spreads. -/
noncomputable def putButterfly (l k r x : ℝ) : ℝ :=
  (putPayoff r x - putPayoff k x) / (r - k) -
    (putPayoff k x - putPayoff l x) / (k - l)

private theorem put_of_le {x k : ℝ} (hx : x ≤ k) : putPayoff k x = k - x :=
  max_eq_left (sub_nonneg.mpr hx)

private theorem put_of_ge {x k : ℝ} (hx : k ≤ x) : putPayoff k x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

/-- The payoff is the hat that equals one at the middle strike. -/
theorem putButterfly_eq_hat {l k r : ℝ} (hl : l < k) (hr : k < r) (x : ℝ) :
    putButterfly l k r x =
      if x ≤ l then 0
      else if x ≤ k then (x - l) / (k - l)
      else if x ≤ r then (r - x) / (r - k)
      else 0 := by
  have hn₁ : k - l ≠ 0 := sub_ne_zero.mpr hl.ne'
  have hn₂ : r - k ≠ 0 := sub_ne_zero.mpr hr.ne'
  by_cases h₁ : x ≤ l
  · rw [ite_eq_left h₁, putButterfly, put_of_le (h₁.trans (hl.trans hr).le),
      put_of_le (h₁.trans hl.le), put_of_le h₁]
    field_simp
    ring
  by_cases h₂ : x ≤ k
  · rw [ite_eq_right h₁, ite_eq_left h₂, putButterfly, put_of_le (h₂.trans hr.le),
      put_of_le h₂, put_of_ge (le_of_not_ge h₁)]
    field_simp
    ring
  by_cases h₃ : x ≤ r
  · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, putButterfly, put_of_le h₃,
      put_of_ge (le_of_not_ge h₂), put_of_ge (le_of_not_ge h₁)]
    simp
  · simp [putButterfly, h₁, h₂, h₃, put_of_ge (le_of_not_ge h₁), put_of_ge (le_of_not_ge h₂),
      put_of_ge (le_of_not_ge h₃)]

theorem putButterfly_nonneg {l k r : ℝ} (hl : l < k) (hr : k < r) (x : ℝ) :
    0 ≤ putButterfly l k r x := by
  rw [putButterfly_eq_hat hl hr]
  split
  · exact le_rfl
  · rename_i h₁
    split
    · exact div_nonneg (sub_nonneg.mpr (le_of_not_ge h₁)) (sub_nonneg.mpr hl.le)
    · split
      · rename_i h₃
        exact div_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hr.le)
      · exact le_rfl

/-- The expected hat is the difference of the two slopes of the quoted put prices. -/
theorem integral_putButterfly (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (l k r : ℝ) :
    ∫ x, putButterfly l k r x ∂μ =
      ((∫ x, putPayoff r x ∂μ) - ∫ x, putPayoff k x ∂μ) / (r - k) -
      ((∫ x, putPayoff k x ∂μ) - ∫ x, putPayoff l x ∂μ) / (k - l) := by
  have hi (p : ℝ) : Integrable (putPayoff p) μ := integrable_putPayoff hμ p
  have hout := integral_sub (((hi r).sub (hi k)).div_const (r - k))
    (((hi k).sub (hi l)).div_const (k - l))
  simpa [putButterfly, Pi.sub_apply, integral_div, integral_sub (hi r) (hi k),
    integral_sub (hi k) (hi l)] using hout

/-- The signed slope difference of any feasible put prices is a nonnegative resource. -/
theorem putPrice_slope_difference_nonneg {I : Type*} (market : OneFixingMarket I)
    (μ : market.Law) {l k r : ℝ} (hl : l < k) (hr : k < r) :
    0 ≤ (market.putPrice μ r - market.putPrice μ k) / (r - k) -
      (market.putPrice μ k - market.putPrice μ l) / (k - l) := by
  change 0 ≤ ((∫ x, putPayoff r x ∂(μ.val : Measure ℝ)) -
      ∫ x, putPayoff k x ∂(μ.val : Measure ℝ)) / (r - k) -
    ((∫ x, putPayoff k x ∂(μ.val : Measure ℝ)) -
      ∫ x, putPayoff l x ∂(μ.val : Measure ℝ)) / (k - l)
  rw [← integral_putButterfly (μ.val : Measure ℝ) μ.2.2.1]
  exact integral_nonneg (putButterfly_nonneg hl hr)

section Replacement

/-- Outside its cell, each put is reproduced exactly by a barycentric pair
with the same mass and first moment. The strike may equal an endpoint. -/
theorem barycentric_replacement_put {l r u v mass moment strike : ℝ}
    (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hm : 0 ≤ mass)
    (hl : u * mass ≤ moment) (hr : moment ≤ v * mass)
    (hstrike : strike ≤ l ∨ r ≤ strike) :
    DufetelleMath.MeasureTheory.lowerAtomMass u v mass moment * putPayoff strike u +
      DufetelleMath.MeasureTheory.upperAtomMass u v mass moment * putPayoff strike v =
    DufetelleMath.MeasureTheory.lowerAtomMass l r mass moment * putPayoff strike l +
      DufetelleMath.MeasureTheory.upperAtomMass l r mass moment * putPayoff strike r := by
  open DufetelleMath.MeasureTheory in
  have hmassUV := atomMass_sum u v mass moment
  open DufetelleMath.MeasureTheory in
  have hmomentUV := atomMass_moment hl hr
  open DufetelleMath.MeasureTheory in
  have hmassLR := atomMass_sum l r mass moment
  have holdL : l * mass ≤ moment := (mul_le_mul_of_nonneg_right hu hm).trans hl
  have holdR : moment ≤ r * mass := hr.trans (mul_le_mul_of_nonneg_right hv hm)
  open DufetelleMath.MeasureTheory in
  have hmomentLR := atomMass_moment holdL holdR
  rcases hstrike with hs | hs
  · simp [put_of_ge hs, put_of_ge (hs.trans hu), put_of_ge (hs.trans (hu.trans huv)),
      put_of_ge (hs.trans (hu.trans (huv.trans hv)))]
  · rw [put_of_le (huv.trans (hv.trans hs)), put_of_le (hv.trans hs),
      put_of_le (hu.trans (huv.trans (hv.trans hs))), put_of_le hs]
    linear_combination strike * hmassUV - hmomentUV - strike * hmassLR + hmomentLR

open DufetelleMath.MeasureTheory

/-- Two physical atoms with prescribed barycentre. -/
noncomputable def barycentricMeasure (u v z : ℝ) : Measure ℝ :=
  ENNReal.ofReal (lowerAtomMass u v 1 z) • Measure.dirac u +
    ENNReal.ofReal (upperAtomMass u v 1 z) • Measure.dirac v

theorem barycentricMeasure_probability {u v z : ℝ} (hu : u ≤ z) (hv : z ≤ v) :
    IsProbabilityMeasure (barycentricMeasure u v z) := by
  have hlo := lowerAtomMass_nonneg (hu.trans hv) (show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa using hv : z ≤ v * 1)
  have hhi := upperAtomMass_nonneg (hu.trans hv) (by simpa using hu : u * 1 ≤ z)
  constructor
  simp [barycentricMeasure, ← ENNReal.ofReal_add hlo hhi, atomMass_sum]

/-- Every payoff integral is the same weighted sum as the two atoms. -/
theorem integral_barycentricMeasure {u v z : ℝ} (hu : u ≤ z) (hv : z ≤ v) (f : ℝ → ℝ) :
    ∫ x, f x ∂barycentricMeasure u v z =
      lowerAtomMass u v 1 z * f u + upperAtomMass u v 1 z * f v := by
  have hlo := lowerAtomMass_nonneg (hu.trans hv) (show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa using hv : z ≤ v * 1)
  have hhi := upperAtomMass_nonneg (hu.trans hv) (by simpa using hu : u * 1 ≤ z)
  have hiu : Integrable f (Measure.dirac u) := integrable_dirac (by finiteness)
  have hiv : Integrable f (Measure.dirac v) := integrable_dirac (by finiteness)
  rw [barycentricMeasure, integral_add_measure (hiu.smul_measure ENNReal.ofReal_ne_top)
    (hiv.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hlo, ENNReal.toReal_ofReal hhi,
    smul_eq_mul, smul_eq_mul]

theorem barycentricMeasure_mean {u v z : ℝ} (hu : u ≤ z) (hv : z ≤ v) :
    ∫ x, x ∂barycentricMeasure u v z = z := by
  rw [integral_barycentricMeasure hu hv (fun x : ℝ => x)]
  simpa [mul_comm] using atomMass_moment (by simpa using hu : u * (1 : ℝ) ≤ z)
    (by simpa using hv : z ≤ v * (1 : ℝ))

/-- The left one-sided column has an exact physical realization for each small positive displacement. -/
theorem left_column_put {l r z δ k : ℝ} (hl : l ≤ z) (hr : z ≤ r)
    (hδ : 0 ≤ δ) (hcell : l ≤ z - δ) (hk : k ≤ l ∨ r ≤ k) :
    (∫ x, putPayoff k x ∂barycentricMeasure (z - δ) r z) =
      ∫ x, putPayoff k x ∂barycentricMeasure l r z := by
  have hz : z - δ ≤ z := sub_le_self _ hδ
  rw [integral_barycentricMeasure hz hr, integral_barycentricMeasure hl hr]
  exact barycentric_replacement_put hcell (hz.trans hr) le_rfl zero_le_one
    (by simpa using hz) (by simpa using hr) hk

/-- The right one-sided column likewise realizes every exterior quoted put exactly. -/
theorem right_column_put {l r z δ k : ℝ} (hl : l ≤ z) (hr : z ≤ r)
    (hδ : 0 ≤ δ) (hcell : z + δ ≤ r) (hk : k ≤ l ∨ r ≤ k) :
    (∫ x, putPayoff k x ∂barycentricMeasure l (z + δ) z) =
      ∫ x, putPayoff k x ∂barycentricMeasure l r z := by
  have hz : z ≤ z + δ := le_add_of_nonneg_right hδ
  rw [integral_barycentricMeasure hl hz, integral_barycentricMeasure hl hr]
  exact barycentric_replacement_put le_rfl (hl.trans hz) hcell zero_le_one
    (by simpa using hl) (by simpa using hz) hk

/-- The expected reward of the left physical column converges to the given left limit. -/
theorem tendsto_left_column {z r value : ℝ} (hzr : z < r) {H : ℝ → ℝ}
    (hH : Tendsto H (𝓝[<] z) (𝓝 value)) :
    Tendsto (fun δ => ∫ x, H x ∂barycentricMeasure (z - δ) r z) (𝓝[>] (0 : ℝ)) (𝓝 value) := by
  let L : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hp : ∀ᶠ d in L, 0 < d := self_mem_nhdsWithin
  have hd : Tendsto (fun d : ℝ => d) L (𝓝 0) := nhdsWithin_le_nhds
  have harg : Tendsto (fun d : ℝ => z - d) L (𝓝[<] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun d hd' => sub_lt_self _ hd'⟩
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  have hargH := hH.comp harg
  have hden : Tendsto (fun d : ℝ => r - z + d) L (𝓝 (r - z)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hd
  have hne : r - z ≠ 0 := sub_ne_zero.mpr hzr.ne'
  have ht : Tendsto (fun d : ℝ => d / (r - z + d)) L (𝓝 0) := by
    have h := hd.div hden hne
    change Tendsto (fun d => d / (r - z + d)) L (𝓝 (0 / (r - z))) at h
    simpa only [zero_div] using h
  have hformula : (fun d => (1 - d / (r - z + d)) * H (z - d) +
      (d / (r - z + d)) * H r) =ᶠ[L] fun d => ∫ x, H x ∂barycentricMeasure (z - d) r z := by
    filter_upwards [hp] with d hd'
    rw [integral_barycentricMeasure (sub_le_self _ hd'.le) hzr.le]
    have hn : z - d ≠ r := ((sub_lt_self _ hd').trans hzr).ne
    have hu : upperAtomMass (z - d) r 1 z = d / (r - z + d) := by
      rw [upperAtomMass, ite_eq_right hn, mul_one]
      congr 1 <;> ring
    simp [lowerAtomMass, hu]
  have hleft := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul hargH
  have hright := ht.mul (tendsto_const_nhds (x := H r))
  have htotal := hleft.add hright
  exact (by simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_def] using htotal :
    Tendsto (fun d => (1 - d / (r - z + d)) * H (z - d) +
      (d / (r - z + d)) * H r) L (𝓝 value)).congr' hformula

/-- The expected reward of the right physical column converges to the given right limit. -/
theorem tendsto_right_column {l z value : ℝ} (hlz : l < z) {H : ℝ → ℝ}
    (hH : Tendsto H (𝓝[>] z) (𝓝 value)) :
    Tendsto (fun δ => ∫ x, H x ∂barycentricMeasure l (z + δ) z) (𝓝[>] (0 : ℝ)) (𝓝 value) := by
  let L : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hp : ∀ᶠ d in L, 0 < d := self_mem_nhdsWithin
  have hd : Tendsto (fun d : ℝ => d) L (𝓝 0) := nhdsWithin_le_nhds
  have harg : Tendsto (fun d : ℝ => z + d) L (𝓝[>] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun d hd' => lt_add_of_pos_right _ hd'⟩
    simpa only [add_zero] using tendsto_const_nhds.add hd
  have hargH := hH.comp harg
  have hden : Tendsto (fun d : ℝ => z - l + d) L (𝓝 (z - l)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hd
  have hn : z - l ≠ 0 := sub_ne_zero.mpr hlz.ne'
  have ht : Tendsto (fun d : ℝ => (z - l) / (z - l + d)) L (𝓝 1) := by
    have h := (tendsto_const_nhds (x := z - l)).div hden hn
    change Tendsto (fun d => (z - l) / (z - l + d)) L (𝓝 ((z - l) / (z - l))) at h
    simpa only [div_self hn] using h
  have hformula : (fun d => (1 - (z - l) / (z - l + d)) * H l +
      ((z - l) / (z - l + d)) * H (z + d)) =ᶠ[L] fun d => ∫ x, H x ∂barycentricMeasure l (z + d) z := by
    filter_upwards [hp] with d hd'
    rw [integral_barycentricMeasure hlz.le (le_add_of_nonneg_right hd'.le)]
    have hn' : l ≠ z + d := (hlz.trans (lt_add_of_pos_right _ hd')).ne
    have hu : upperAtomMass l (z + d) 1 z = (z - l) / (z - l + d) := by
      rw [upperAtomMass, ite_eq_right hn', mul_one]
      congr 1
      ring
    simp [lowerAtomMass, hu]
  have hleft := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul (tendsto_const_nhds (x := H l))
  have hright := ht.mul hargH
  have htotal := hleft.add hright
  exact (by simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_def] using htotal :
    Tendsto (fun d => (1 - (z - l) / (z - l + d)) * H l +
      ((z - l) / (z - l + d)) * H (z + d)) L (𝓝 value)).congr' hformula

end Replacement

end DufetelleMath.MathematicalFinance
