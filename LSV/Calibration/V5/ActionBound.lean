/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScoreRate

/-!
# Uniform generator control for tests which need not vanish at the boundary
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


theorem Bounds.small_growth (B : Bounds P D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ d.domain,
      |d.b w| + d.eta w^2 ≤ C + δ * P.R (w.1,w.2.2) := by
  have hh := Real.HolderConjugate.conjExponent B.one_lt
  have hc := B.positive
  have hp := hh.symm.pos
  have hh' := hh.pos
  let a := (2*B.C) / (δ*B.h)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(a^(conjExponent B.h) / conjExponent B.h) / a,by positivity,fun w hw => ?_⟩
  have hb : (|d.b w| + d.eta w^2)^B.h ≤ 2*B.C*P.R (w.1,w.2.2) := by
    convert B.growth w hw _ hw.2 using 1
    ring
  have hy := Real.young_inequality_of_nonneg
    (by positivity : 0 ≤ |d.b w| + d.eta w^2) ha.le hh
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [add_mul _ (δ * _) a,div_mul_cancel₀ _ ha.ne']
  refine hy.trans ((add_le_add_left (div_le_div_of_nonneg_right hb hh'.le) _).trans ?_)
  exact le_of_eq (by unfold a; field_simp; ring)

private theorem test_size (φ : smoothCompactTests) :
    ∃ M : ℝ, 0 < M ∧ ∀ w, |dx (dx φ) w - dx φ w| ≤ M ∧
      |dy φ w| ≤ M ∧ |dy (dy φ) w| ≤ M ∧ |dy (dx φ) w| ≤ M := by
  let b (f : smoothCompactTests) := ‖boundedTest f‖
  have h (f : smoothCompactTests) (w : ℝ × ℝ) : |f w| ≤ b f :=
    (boundedTest f).norm_coe_le_norm _
  refine ⟨1+b (dx (dx φ))+b (dx φ)+b (dy φ)+b (dy (dy φ))+b (dy (dx φ)),
    by unfold b; positivity,fun w => ?_⟩
  have h₁ := h (dx (dx φ)) w
  have h₂ := h (dx φ) w
  have h₃ := h (dy φ) w
  have h₄ := h (dy (dy φ)) w
  have h₅ := h (dy (dx φ)) w
  refine ⟨(abs_sub _ _).trans ?_,?_⟩ <;> try refine ⟨?_,?_,?_⟩
  all_goals linarith [abs_nonneg (dx (dx φ) w),abs_nonneg (dx φ w),abs_nonneg (dy φ w),
    abs_nonneg (dy (dy φ) w),abs_nonneg (dy (dx φ) w)]

private theorem action_size {a b e ρ M u v w z : ℝ} (ha : 0 ≤ a)
    (hρ : |ρ| ≤ 1) (hm : 0 < M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hw : |w| ≤ M) (hz : |z| ≤ M) :
    |a/2*u + b*v + e^2/2*w + ρ*e*√a*z| ≤ 2*M*(a + (|b| + e^2)) := by
  have hx : |ρ*e*√a| ≤ a + e^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hρ)
      (sqrt_nonneg _)).trans ?_
    nlinarith [sq_nonneg (|e|-√a),sq_abs e,sq_sqrt ha,sq_nonneg e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
  rw [abs_mul,abs_mul b,abs_mul (e^2/2),abs_mul (ρ*e*√a),
    abs_of_nonneg (by positivity : 0 ≤ a/2),
    abs_of_nonneg (by positivity : 0 ≤ e^2/2)]
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hu (by positivity)) (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left hw (by positivity))) (mul_le_mul hx hz (abs_nonneg _)
      (by positivity))).trans ?_
  linarith [mul_nonneg ha hm.le,mul_nonneg (sq_nonneg e) hm.le,
    mul_nonneg (abs_nonneg b) hm.le]

/-- The factor cost has arbitrary small prefactor. The price contribution
uses the exact conditional normalization, even in the mixed term. -/
theorem Bounds.generator_bound (B : Bounds P D) (H : Target d)
    (φ : smoothCompactTests) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι] (A : Stage P ι),
      (P.rate + 4*P.alpha)*d.T^2 ≤ A.L → ∀ z,
      |A.generator φ z| ≤ K + δ * A.mean (Potential.lift P.R) z := by
  obtain ⟨M,hM,m⟩ := test_size φ
  obtain ⟨C,hC,k⟩ := B.small_growth (div_pos hδ (by positivity : 0 < 2*M))
  refine ⟨2*M*|H.amax| + 2*M*C,by positivity,?_⟩
  intro ι inst A hL z
  have ht := Ioc_subset_Icc_self z.1.property
  have hr := A.integrable_grade hL (z := z) (Grade.fields P ht).1 (by decide)
  have hw := A.integrable_grade hL (z := z) (A.grade_weight B z) (by decide)
  have hc : Integrable (fun _ : ℝ => 2*M*C) (A.law z) := integrable_const _
  have hi := (hw.const_mul (2*M*|H.amax|)).fun_add hc
  obtain ⟨ha,he⟩ := A.generator_eq hL B H φ z
  have hb : (∫ y, |A.action φ z y| ∂A.law z) ≤
      ∫ y, (2*M*|H.amax| * A.weight z y + 2*M*C) + δ*P.R (z.1,y) ∂A.law z := by
    refine integral_mono_ae ha.abs (hi.fun_add (hr.const_mul δ)) ?_
    filter_upwards [A.supported z] with y hy
    let w : Point := (z.1,z.2.2,y)
    have h₀ : w ∈ d.domain := ⟨ht,hy⟩
    have hu := H.bounds _ ht z.2.2
    have hv := A.weight_pos hL B z hy
    have hp : 0 ≤ d.a (w.1,w.2.1)*d.normalized w / A.mean d.normalized z := by
      rw [mul_div_assoc]
      exact mul_nonneg (H.amin_pos.le.trans hu.1) hv.le
    have h₁ := mul_le_mul_of_nonneg_right (hu.2.trans (le_abs_self _)) hv.le
    obtain ⟨h₂,h₃,h₄,h₅⟩ := m w.2
    refine (action_size hp (d.correlation _ ht z.2.2 _ hy).le hM h₂ h₃ h₄ h₅).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ (k w h₀)) (by positivity : 0 ≤ 2*M)).trans ?_
    dsimp only [w]
    exact le_of_eq (by field_simp; ring)
  rw [he,A.mean_law]
  refine (abs_integral_le_integral_abs).trans (hb.trans ?_)
  rw [integral_add hi (hr.const_mul _),integral_add (hw.const_mul _) hc,integral_const_mul,
    A.unit_weight hL B,mul_one,integral_const,probReal_univ,one_smul,integral_const_mul]
  exact le_rfl

end
end LSV.Calibration.V5
