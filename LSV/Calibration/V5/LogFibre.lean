/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogCost

/-!
# Fibre bound for the logarithmic mean and its derivative on a positive time strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (testDx projectTest_smooth)
namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}


include hL in
theorem log_conditional (H : Target d) {r δ : ℝ} (hr : B.Allows r)
    (hδ : 0 < δ) (ht : δ ≤ A.t) {x : ℝ} (hx : B.Good A.t x)
    (hi : Integrable (fun y => B.cost (r/(2-r)) (A.mean d.normalized (A.input v x))
      (A.t,x,y)) (A.law (A.input v x))) :
    let z := A.input v x
    let c := ∫ y, B.cost (r/(2-r)) (A.mean d.normalized z) (A.t,x,y) ∂A.law z
    |A.logMean v x|^r + |A.logSlope φ v D x|^r ≤
      1 + 4*(2+c) + 2^(r-1) * (1+c + (δ^r)⁻¹ *
        ((H.amin⁻¹+1)*A.t^2*A.dissipationMean φ z + c)) := by
  intro z c
  let m := A.law z
  let b := fun y => d.normalized (A.t,x,y)
  let l := fun y => D.l (A.t,x,y)
  let ω := fun y => d.gap (A.t,x,y)
  let k := fun y => B.cost (r/(2-r)) (A.mean d.normalized z) (A.t,x,y)
  let a := fun y => A.weight z y * l y^2 / ω y
  have h₀ := Ioc_subset_Icc_self A.ht
  have hb : ∀ᵐ y ∂m, b y + (b y)⁻¹ ≤ 2 + k y ∧ 0 ≤ a y ∧ a y ≤ k y :=
    (A.supported z).mono fun y hy => B.log_cost (w := (A.t,x,y)) ⟨h₀,hy⟩
      (A.denominator_pos hL B z) hr.one_lt_ratio
  have h₁ : Integrable b m := A.law_integrable hL B.variance_growth.1 z
  have h₂ : Integrable (fun y => (b y)⁻¹) m := A.law_integrable hL B.variance_growth.2 z
  have h₃ : ∀ᵐ y ∂m, 0 < b y :=
    (A.supported z).mono fun _ hy => div_pos (d.V_pos _ h₀ _ _ hy) (d.scale.positive _)
  have hc : (∫ y, b y ∂m) + (∫ y, (b y)⁻¹ ∂m) ≤ 2+c := by
    have hh := integral_mono_ae (h₁.fun_add h₂) ((integrable_const 2).fun_add hi)
      (hb.mono fun _ hy => hy.1)
    rw [integral_add h₁ h₂,integral_add (integrable_const _) hi,integral_const,
      probReal_univ,one_smul] at hh
    exact hh
  apply add_le_add
  · rw [logMean,A.mean_law]
    exact (log_value hr.1 hr.2.1 h₃ h₁ h₂).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hc (by norm_num)) _)
  have ho : ∀ᵐ y ∂m, 0 < ω y ∧ ω y ≤ 1 :=
    (A.supported z).mono fun y hy => d.gap_bounds (w := (A.t,x,y)) ⟨h₀,hy⟩
  have hw : ∀ᵐ y ∂m, 0 ≤ A.weight z y :=
    (A.supported z).mono fun _ hy => (A.weight_pos hL B z hy).le
  have hm : Measurable (fun y : ℝ => (A.t,x,y)) := by fun_prop
  have ha : Measurable a := ((A.grade_weight B z).measurable.mul
    ((D.ml.comp hm).pow_const (2:ℕ))).div (measurable_const.sub (d.mrho.comp hm).norm)
  have hj : Integrable a m := hi.mono_nonneg ha.aestronglyMeasurable
    (hb.mono fun _ hy => hy.2.1) (hb.mono fun _ hy => hy.2.2)
  have hk : (∫ y, a y ∂m) ≤ c := integral_mono_ae hj hi (hb.mono fun _ hy => hy.2.2)
  have hu := A.integrable_grade hL (z := z) (A.grade_weight B z) (by decide)
  have hl := A.integrable_grade hL (z := z)
    ((A.grade_weight B z).mul (hx.derivatives h₀).2.2) (by decide)
  have hf := A.integrable_grade hL (z := z) (A.grade_centered φ z) (by decide)
  obtain ⟨he,hg⟩ := A.centered_power φ hL H hr hδ z ht hi
  rw [A.logSlope_eq φ v hL hx]
  exact (log_slope (l := l) hr.1 hr.2.1 ho hw hu (A.unit_weight hL B z) hl hj hf he).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hk _) hg) (by positivity))

end Stage
end
end LSV.Calibration.V5
