/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.Fibre
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

-- Normalized numerator difference on a single good fibre.
theorem normalized_fibre_L1 (f g : Y → ℝ)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y)
    (hA : 0 < ∫ y,f y ∂ν) (hB : 0 < ∫ y,g y ∂ν) :
    let A := ∫ y,f y ∂ν
    let B := ∫ y,g y ∂ν
    let d := ∫ y,|f y-g y| ∂ν
    let L := ∫ y,|f y/A-g y/B| ∂ν
    L ≤ 2 ∧ L ≤ 2*d/A := by
  dsimp only
  let A := ∫ y,f y ∂ν
  let B := ∫ y,g y ∂ν
  let d := ∫ y,|f y-g y| ∂ν
  let n₁ := fun y=>f y/A
  let n₂ := fun y=>g y/B
  have hn₁ : Integrable n₁ ν := hf.div_const A
  have hn₂ : Integrable n₂ ν := hg.div_const B
  have hm₁ : (∫ y,n₁ y ∂ν)=1 := by
    simp only [n₁,integral_div,A]; exact div_self hA.ne'
  have hm₂ : (∫ y,n₂ y ∂ν)=1 := by
    simp only [n₂,integral_div,B]; exact div_self hB.ne'
  change (∫ y,|n₁ y-n₂ y| ∂ν)≤2 ∧ (∫ y,|n₁ y-n₂ y| ∂ν)≤2*d/A
  have hi := (hn₁.sub hn₂).abs
  have hmass := integral_mono hi (hn₁.add hn₂) (fun y=>by
    change |n₁ y-n₂ y| ≤ n₁ y+n₂ y
    apply abs_le.mpr
    have h1 := div_nonneg (hf0 y) hA.le
    have h2 := div_nonneg (hg0 y) hB.le
    dsimp [n₁,n₂]; constructor <;> linarith)
  change (∫ y, |n₁ y - n₂ y| ∂ν) ≤ ∫ y, n₁ y + n₂ y ∂ν at hmass
  rw [integral_add hn₁ hn₂,hm₁,hm₂] at hmass
  have hAB : |B-A|≤d := by
    have hh := norm_integral_le_integral_norm (μ := ν) (fun y=>g y-f y)
    rw [integral_sub hg hf] at hh
    simpa only [Real.norm_eq_abs,abs_sub_comm, A,B,d] using hh
  let c := |B-A| /(A*B)
  have hsum : Integrable (fun y=>|f y-g y| /A+c*g y) ν :=
    ((hf.sub hg).abs.div_const A).add (hg.const_mul c)
  have hb := integral_mono hi hsum (fun y=>by
    change |f y/A-g y/B| ≤ |f y-g y| /A+c*g y
    have hh := normalized_sub_bound (f y) (g y) A B (hg0 y) hA hB
    calc
      _ ≤ |f y-g y| /A+g y*|B-A| /(A*B) := hh
      _ = _ := by dsimp [c]; ring)
  have hdA : Integrable (fun y => |f y - g y| / A) ν := (hf.sub hg).abs.div_const A
  have he : (∫ y,|f y-g y| /A+c*g y ∂ν)=d/A+|B-A| /A := by
    rw [integral_add hdA (hg.const_mul c),integral_div,integral_const_mul]
    change d/A+c*B=d/A+|B-A| /A
    have hA' : A ≠ 0 := hA.ne'
    have hB' : B ≠ 0 := hB.ne'
    dsimp only [c]
    field_simp [hA', hB'] <;> ring
  rw [he] at hb
  refine ⟨by linarith, hb.trans ?_⟩
  have hh := div_le_div_of_nonneg_right hAB hA.le
  rw [mul_div_assoc]; linarith

-- Two good fibres; all quantities are actual integrals.
theorem good_fibre_L1 (f g : Y → ℝ) (q₁ q₂ : ℝ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y)
    (hA : 0 < ∫ y,f y ∂ν) (hB : 0 < ∫ y,g y ∂ν) :
    let A := ∫ y,f y ∂ν
    let B := ∫ y,g y ∂ν
    let d := ∫ y,|f y-g y| ∂ν
    (∫ y,|q₁*(f y/A)-q₂*(g y/B)| ∂ν) ≤
      |q₁-q₂| +2*min q₁ (d/(A/q₁)) := by
  dsimp only
  let A := ∫ y,f y ∂ν
  let B := ∫ y,g y ∂ν
  let d := ∫ y,|f y-g y| ∂ν
  let n₁ := fun y=>f y/A
  let n₂ := fun y=>g y/B
  let L := ∫ y,|n₁ y-n₂ y| ∂ν
  have hn₁ : Integrable n₁ ν := hf.div_const A
  have hn₂ : Integrable n₂ ν := hg.div_const B
  have hmass : (∫ y,n₂ y ∂ν)=1 := by
    simp only [n₂,integral_div,B]; exact div_self hB.ne'
  have hnorm := normalized_fibre_L1 ν f g hf hg hf0 hg0 hA hB
  change L≤2 ∧ L≤2*d/A at hnorm
  have hb := integral_mono ((hn₁.const_mul q₁).sub (hn₂.const_mul q₂)).abs
    (((hn₁.sub hn₂).abs.const_mul q₁).add (hn₂.const_mul |q₁-q₂|))
    (fun y=>marginal_pointwise_bound q₁ q₂ (n₁ y) (n₂ y) hq₁.le (div_nonneg (hg0 y) hB.le))
  change (∫ y, |q₁ * n₁ y - q₂ * n₂ y| ∂ν) ≤
    ∫ y, q₁ * |n₁ y - n₂ y| + |q₁ - q₂| * n₂ y ∂ν at hb
  have hscaled : Integrable (fun y => q₁ * |n₁ y - n₂ y|) ν :=
    (hn₁.sub hn₂).abs.const_mul q₁
  rw [integral_add hscaled (hn₂.const_mul |q₁ - q₂|),
    integral_const_mul,integral_const_mul,hmass,mul_one] at hb
  change (∫ y,|q₁*n₁ y-q₂*n₂ y| ∂ν) ≤ q₁*L+|q₁-q₂| at hb
  have hmin := normalized_min_bound q₁ d A (A/q₁) (q₁*L) hq₁
    (div_pos hA hq₁) (by field_simp [hq₁.ne'])
    (by nlinarith [mul_le_mul_of_nonneg_left hnorm.1 hq₁.le])
    (by have hh:=mul_le_mul_of_nonneg_left hnorm.2 hq₁.le; ring_nf at hh ⊢; exact hh)
  linarith
end
end LSV.FluxEstimates
