/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentSpatialCurrents

/-! Physical normalization and principal coercivity on one price fibre. -/

open MeasureTheory Set LSV
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

/-- On one period, normalization of the reference density and the variance
tilt produces the fibre probability and the unit tilted mass. -/
theorem tangent_normalized_fibre (π m : ℝ → ℝ) (cπ : Continuous π)
    (hπ : ∀ y, 0 ≤ π y)
    (hπ₁ : ∫ y in (0 : ℝ)..1, π y = 1)
    (hm₁ : ∫ y in (0 : ℝ)..1, π y * m y = 1) :
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    let μ := ν.withDensity (fun y => ENNReal.ofReal (π y))
    IsProbabilityMeasure μ ∧ (∫ y, m y ∂μ) = 1 := by
  intro ν μ
  have intπ : Integrable π ν := (cπ.intervalIntegrable 0 1).1
  refine ⟨LSV.withDensity_probability ν π intπ (ae_of_all _ hπ) ?_, ?_⟩
  · simpa only [intervalIntegral.integral_of_le zero_le_one] using hπ₁
  · rw [LSV.integral_withDensity_ofReal ν π cπ.aemeasurable (ae_of_all _ hπ)]
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hm₁

/-- A continuous coefficient or score is integrable under the reference
density on a compact period. -/
private theorem tangent_fibre_integrable (π h : ℝ → ℝ) (cπ : Continuous π) (ch : Continuous h) :
    Integrable h ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun y => ENNReal.ofReal (π y))) := by
  apply (integrable_withDensity_iff cπ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  have hi : Integrable (fun y => h y * max (π y) 0) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((ch.mul (cπ.max continuous_const)).intervalIntegrable 0 1).1
  simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using hi

/-- The dissipative part for a smooth normalized reference fibre with its
actual density and centred horizontal derivative. The fibre probability,
the tilted mass and the zero mean are all derived from physical integrals. -/
theorem tangent_normalized_fibre_principal (π m η ρ u ux uy C' : ℝ → ℝ)
    (a ρmax M : ℝ) (cπ : Continuous π) (cm : Continuous m)
    (cη : Continuous η) (cρ : Continuous ρ) (cu : Continuous u)
    (cux : Continuous ux) (cuy : Continuous uy) (cC' : Continuous C')
    (hπpos : ∀ y, 0 < π y) (hmpos : ∀ y, 0 < m y)
    (hπ₁ : ∫ y in (0 : ℝ)..1, π y = 1)
    (hm₁ : ∫ y in (0 : ℝ)..1, π y * m y = 1)
    (hux₀ : ∫ y in (0 : ℝ)..1, ux y = 0)
    (ha : 0 < a) (hρmax : ρmax < 1) (hρ : ∀ y, |ρ y| ≤ ρmax)
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (tangentMixedCoefficient a m η ρ) (C' y) y)
    (hu : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt u (uy y) y)
    (hCperiod : tangentMixedCoefficient a m η ρ 1 = tangentMixedCoefficient a m η ρ 0)
    (huperiod : u 1 = u 0) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |C' y| ≤ M) :
    let z := fun y => ux y / π y
    let w := fun y => uy y / π y
    let D := ∫ y in (0 : ℝ)..1, m y * ux y
    let V := ∫ y in (0 : ℝ)..1, π y * (m y * (z y - D)^2)
    let W := ∫ y in (0 : ℝ)..1, π y * (η y * w y)^2
    let J := ∫ y in (0 : ℝ)..1, π y * (m y)⁻¹
    (1 - ρmax) * a / 4 * V + (1 - ρmax) / 2 * W ≤
      (∫ y in (0 : ℝ)..1, π y * tangentPrincipalDensity a m η ρ z w D y) +
        (J - 1) * (M^2 * ∫ y in (0 : ℝ)..1, (u y)^2) / ((1 - ρmax) * a) := by
  intro z w D V W J
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let μ := ν.withDensity (fun y => ENNReal.ofReal (π y))
  have π₀ (y : ℝ) : π y ≠ 0 := (hπpos y).ne'
  obtain ⟨hprob,hmass⟩ := tangent_normalized_fibre π m cπ (fun y => (hπpos y).le) hπ₁ hm₁
  have : IsProbabilityMeasure μ := hprob
  have cz : Continuous z := cux.div cπ π₀
  have cw : Continuous w := cuy.div cπ π₀
  have i {F : ℝ → ℝ} (cF : Continuous F) : Integrable F μ := tangent_fibre_integrable π F cπ cF
  have int (F : ℝ → ℝ) : ∫ y, F y ∂μ = ∫ y in (0 : ℝ)..1, π y * F y := by
    rw [LSV.integral_withDensity_ofReal ν π cπ.aemeasurable
      (ae_of_all _ fun y => (hπpos y).le), intervalIntegral.integral_of_le zero_le_one]
  have hz : (∫ y, z y ∂μ) = 0 := by
    rw [int]
    simpa only [z, mul_div_cancel₀ _ (π₀ _)] using hux₀
  have hD : tangentTiltedMean μ m z = D := by
    unfold tangentTiltedMean
    rw [int]
    apply intervalIntegral.integral_congr
    intro y _
    change π y * (m y * (ux y / π y)) = m y * ux y
    field_simp [π₀ y]
  have cC : Continuous (tangentMixedCoefficient a m η ρ) :=
    (cρ.mul (Real.continuous_sqrt.comp (continuous_const.mul cm))).mul cη
  have iV : Integrable (fun y => m y * (z y - tangentTiltedMean μ m z)^2) μ :=
    i (cm.mul ((cz.sub continuous_const).pow 2))
  have ic : Integrable (centredTangentDensity a m η ρ z w (tangentTiltedMean μ m z)) μ := by
    apply i
    unfold centredTangentDensity
    exact ((continuous_const.mul (cm.mul ((cz.sub continuous_const).pow 2))).add
      ((cC.mul (cz.sub continuous_const)).mul cw)).add (((cη.mul cw).pow 2).div_const 2)
  have he := tangent_periodic_principal_energy (μ := μ) π m η ρ z w u C' uy a ρmax M
    rfl cπ.aemeasurable (ae_of_all _ hπpos) (fun _ => rfl) ha hρmax (ae_of_all _ hρ)
    (ae_of_all _ hmpos) (i cm) hmass (i (cm.inv₀ fun y => (hmpos y).ne'))
    (i cz) hz (i (cm.mul cz)) iV (i ((cη.mul cw).pow 2)) ic (i (cC.mul cw))
    hC hu cC' cu (cuy.intervalIntegrable _ _) hCperiod huperiod hM
  dsimp only at he
  rw [hD, int, int, int, int] at he
  exact he

/-- For the normalized reference fibre, the centred horizontal and vertical
energies control the unweighted squares of both components of the gradient. -/
theorem tangent_normalized_fibre_gradients (π m η ux uy : ℝ → ℝ)
    (P m₀ η₀ : ℝ) (cπ : Continuous π) (cm : Continuous m) (cη : Continuous η)
    (cux : Continuous ux) (cuy : Continuous uy)
    (hπpos : ∀ y, 0 < π y) (hmpos : ∀ y, 0 < m y)
    (hπP : ∀ y ∈ Icc (0 : ℝ) 1, π y ≤ P) (hP : 0 ≤ P)
    (hm₀ : 0 < m₀) (hη₀ : 0 ≤ η₀)
    (hmlow : ∀ y ∈ Icc (0 : ℝ) 1, m₀ ≤ m y)
    (hηlow : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ η y)
    (hπ₁ : ∫ y in (0 : ℝ)..1, π y = 1)
    (hm₁ : ∫ y in (0 : ℝ)..1, π y * m y = 1)
    (hux₀ : ∫ y in (0 : ℝ)..1, ux y = 0) :
    let z := fun y => ux y / π y
    let w := fun y => uy y / π y
    let D := ∫ y in (0 : ℝ)..1, m y * ux y
    let V := ∫ y in (0 : ℝ)..1, π y * (m y * (z y - D)^2)
    let W := ∫ y in (0 : ℝ)..1, π y * (η y * w y)^2
    let J := ∫ y in (0 : ℝ)..1, π y * (m y)⁻¹
    m₀ * (∫ y in (0 : ℝ)..1, (ux y)^2) ≤ P * J * V ∧
      η₀^2 * (∫ y in (0 : ℝ)..1, (uy y)^2) ≤ P * W ∧ J ≤ m₀⁻¹ := by
  intro z w D V W J
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let μ := ν.withDensity (fun y => ENNReal.ofReal (π y))
  have π₀ (y : ℝ) : π y ≠ 0 := (hπpos y).ne'
  obtain ⟨hprob,hmass⟩ := tangent_normalized_fibre π m cπ (fun y => (hπpos y).le) hπ₁ hm₁
  have : IsProbabilityMeasure μ := hprob
  have cz : Continuous z := cux.div cπ π₀
  have cw : Continuous w := cuy.div cπ π₀
  have i {F : ℝ → ℝ} (cF : Continuous F) : Integrable F μ := tangent_fibre_integrable π F cπ cF
  have int (F : ℝ → ℝ) : ∫ y, F y ∂μ = ∫ y in (0 : ℝ)..1, π y * F y := by
    rw [LSV.integral_withDensity_ofReal ν π cπ.aemeasurable
      (ae_of_all _ fun y => (hπpos y).le), intervalIntegral.integral_of_le zero_le_one]
  have hz : (∫ y, z y ∂μ) = 0 := by
    rw [int]
    refine (intervalIntegral.integral_congr ?_).trans hux₀
    intro y _
    exact mul_div_cancel₀ _ (π₀ y)
  have hD : tangentTiltedMean μ m z = D := by
    unfold tangentTiltedMean
    rw [int]
    apply intervalIntegral.integral_congr
    intro y _
    change π y * (m y * (ux y / π y)) = m y * ux y
    field_simp [π₀ y]
  have cmi : Continuous (fun y => (m y)⁻¹) := cm.inv₀ fun y => (hmpos y).ne'
  have haes : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := by
    apply (withDensity_absolutelyContinuous ν (fun y => ENNReal.ofReal (π y))).ae_le
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hy => ⟨hy.1.le, hy.2⟩)
  have hhor := (tangent_horizontal_energy μ m z m₀ (ae_of_all _ hmpos)
    (haes.mono hmlow) (i cm) (i cmi) (i cz) (i (cm.mul cz)) (i (cz.pow 2))
    hmass hz (i (cm.mul ((cz.sub continuous_const).pow 2)))).1
  rw [hD, int, int, int] at hhor
  have hraw (v : ℝ → ℝ) (cv : Continuous v) :
      ∫ y in (0 : ℝ)..1, (v y)^2 ≤ P * ∫ y in (0 : ℝ)..1, π y * (v y / π y)^2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ((cv.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (cπ.mul ((cv.div cπ π₀).pow 2))).intervalIntegrable _ _) ?_
    intro y hy
    calc
      (v y)^2 = (π y * π y) * (v y / π y)^2 := by field_simp [π₀ y]
      _ ≤ (P * π y) * (v y / π y)^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hπP y hy) (hπpos y).le) (sq_nonneg _)
      _ = P * (π y * (v y / π y)^2) := mul_assoc _ _ _
  have hsv : η₀^2 * (∫ y in (0 : ℝ)..1, π y * (w y)^2) ≤ W := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul (cπ.mul (cw.pow 2))).intervalIntegrable _ _)
      ((cπ.mul ((cη.mul cw).pow 2)).intervalIntegrable _ _) ?_
    intro y hy
    rw [mul_pow, mul_left_comm (η₀^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη₀ (hηlow y hy) 2) (sq_nonneg _))
      (hπpos y).le
  have hJ : (∫ y, (m y)⁻¹ ∂μ) ≤ m₀⁻¹ := by
    refine (integral_mono_ae (i cmi) (integrable_const (m₀⁻¹ : ℝ)) (haes.mono ?_)).trans_eq ?_
    · intro y hy
      exact inv_anti₀ hm₀ (hmlow y hy)
    · simp
  rw [int] at hJ
  refine ⟨?_, ?_, hJ⟩
  · calc
      _ ≤ m₀ * (P * ∫ y in (0 : ℝ)..1, π y * (z y)^2) :=
        mul_le_mul_of_nonneg_left (hraw ux cux) hm₀.le
      _ = P * (m₀ * ∫ y in (0 : ℝ)..1, π y * (z y)^2) := mul_left_comm _ _ _
      _ ≤ P * ((∫ y in (0 : ℝ)..1, π y * (m y)⁻¹) * V) :=
        mul_le_mul_of_nonneg_left hhor hP
      _ = P * J * V := (mul_assoc _ _ _).symm
  · calc
      _ ≤ η₀^2 * (P * ∫ y in (0 : ℝ)..1, π y * (w y)^2) :=
        mul_le_mul_of_nonneg_left (hraw uy cuy) (sq_nonneg _)
      _ = P * (η₀^2 * ∫ y in (0 : ℝ)..1, π y * (w y)^2) := mul_left_comm _ _ _
      _ ≤ P * W := mul_le_mul_of_nonneg_left hsv hP

/-- Convert the principal fibre dissipation into physical gradient control.
The lower bounds for the horizontal variance and the vertical coefficient
can differ, and both are retained in the common dissipation constant. -/
theorem tangent_fibre_gradient_coercivity {a α P J m₀ η₀ Qx Qy V W : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hP : 0 < P) (hJ : 0 < J)
    (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hQx : 0 ≤ Qx) (hQy : 0 ≤ Qy)
    (hhor : m₀ * Qx ≤ P * J * V) (hver : η₀^2 * Qy ≤ P * W) :
    let γ := min (α * a / 4 * (m₀ / (P * J))) (α / 2 * (η₀^2 / P))
    0 < γ ∧ γ * (Qx + Qy) ≤ α * a / 4 * V + α / 2 * W := by
  intro γ
  have P₁ : 0 < P * J := mul_pos hP hJ
  have hx : (m₀ / (P * J)) * Qx ≤ V := by
    rw [div_mul_eq_mul_div, div_le_iff₀ P₁, mul_comm V]
    exact hhor
  have hy : (η₀^2 / P) * Qy ≤ W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hP, mul_comm W]
    exact hver
  have hpx : 0 < α * a / 4 := by positivity
  have hpy : 0 < α / 2 := by positivity
  refine ⟨lt_min (mul_pos hpx (div_pos hm₀ P₁)) (mul_pos hpy (div_pos (by positivity) hP)), ?_⟩
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hQx).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx hpx.le)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hQy).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy hpy.le)

/-- Uniform physical coercivity on one fibre. The constants use only the
coefficient bounds, including the original open correlation bound. -/
theorem tangent_normalized_fibre_coercive (π m η ρ u ux uy C' : ℝ → ℝ)
    (a a₀ ρmax M P m₀ η₀ : ℝ) (cπ : Continuous π) (cm : Continuous m)
    (cη : Continuous η) (cρ : Continuous ρ) (cu : Continuous u)
    (cux : Continuous ux) (cuy : Continuous uy) (cC' : Continuous C')
    (hπpos : ∀ y, 0 < π y) (hmpos : ∀ y, 0 < m y)
    (hπP : ∀ y ∈ Icc (0 : ℝ) 1, π y ≤ P) (hP : 0 < P)
    (hm₀ : 0 < m₀) (hη₀ : 0 < η₀)
    (hmlow : ∀ y ∈ Icc (0 : ℝ) 1, m₀ ≤ m y)
    (hηlow : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ η y)
    (hπ₁ : ∫ y in (0 : ℝ)..1, π y = 1)
    (hm₁ : ∫ y in (0 : ℝ)..1, π y * m y = 1)
    (hux₀ : ∫ y in (0 : ℝ)..1, ux y = 0)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hρmax : ρmax < 1) (hρ : ∀ y, |ρ y| ≤ ρmax)
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (tangentMixedCoefficient a m η ρ) (C' y) y)
    (hu : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt u (uy y) y)
    (hCperiod : tangentMixedCoefficient a m η ρ 1 = tangentMixedCoefficient a m η ρ 0)
    (huperiod : u 1 = u 0) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |C' y| ≤ M) :
    let α := 1 - ρmax
    let γ := min (α * a₀ / 4 * (m₀ / (P * m₀⁻¹))) (α / 2 * (η₀^2 / P))
    let B := m₀⁻¹ * M^2 / (α * a₀)
    let z := fun y => ux y / π y
    let w := fun y => uy y / π y
    let D := ∫ y in (0 : ℝ)..1, m y * ux y
    0 < γ ∧ 0 ≤ B ∧
      γ * ((∫ y in (0 : ℝ)..1, (ux y)^2) + ∫ y in (0 : ℝ)..1, (uy y)^2) ≤
        (∫ y in (0 : ℝ)..1, π y * tangentPrincipalDensity a m η ρ z w D y) +
          B * ∫ y in (0 : ℝ)..1, (u y)^2 := by
  intro α γ B z w D
  let V := ∫ y in (0 : ℝ)..1, π y * (m y * (z y - D)^2)
  let W := ∫ y in (0 : ℝ)..1, π y * (η y * w y)^2
  let J := ∫ y in (0 : ℝ)..1, π y * (m y)⁻¹
  let U := ∫ y in (0 : ℝ)..1, (u y)^2
  let Qx := ∫ y in (0 : ℝ)..1, (ux y)^2
  let Qy := ∫ y in (0 : ℝ)..1, (uy y)^2
  let E := ∫ y in (0 : ℝ)..1, π y * tangentPrincipalDensity a m η ρ z w D y
  have hα : 0 < α := sub_pos.mpr hρmax
  have hapos : 0 < a := ha₀.trans_le ha
  have hinv : 0 < m₀⁻¹ := inv_pos.mpr hm₀
  have hpos (v : ℝ → ℝ) (hv : ∀ y, 0 ≤ v y) : (0 : ℝ) ≤ ∫ y in (0 : ℝ)..1, v y :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one hv
  have hV : 0 ≤ V := hpos _ (fun y => mul_nonneg (hπpos y).le (mul_nonneg (hmpos y).le (sq_nonneg _)))
  have hU : 0 ≤ U := hpos _ (fun _ => sq_nonneg _)
  have he : α * a / 4 * V + α / 2 * W ≤ E + (J - 1) * (M^2 * U) / (α * a) :=
    tangent_normalized_fibre_principal π m η ρ u ux uy C' a ρmax M cπ cm cη cρ cu cux cuy cC'
      hπpos hmpos hπ₁ hm₁ hux₀ hapos hρmax hρ hC hu hCperiod huperiod hM
  have hab : m₀ * Qx ≤ P * J * V ∧ η₀^2 * Qy ≤ P * W ∧ J ≤ m₀⁻¹ :=
    tangent_normalized_fibre_gradients π m η ux uy P m₀ η₀ cπ cm cη cux cuy
      hπpos hmpos hπP hP.le hm₀ hη₀.le hmlow hηlow hπ₁ hm₁ hux₀
  have hJ : m₀ * Qx ≤ P * m₀⁻¹ * V := hab.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab.2.2 hP.le) hV)
  have hh : 0 < γ ∧ γ * (Qx + Qy) ≤ α * a₀ / 4 * V + α / 2 * W :=
    tangent_fibre_gradient_coercivity ha₀ hα hP hinv hm₀ hη₀
      (hpos _ (fun _ => sq_nonneg _)) (hpos _ (fun _ => sq_nonneg _)) hJ hab.2.1
  have hA : α * a₀ / 4 * V ≤ α * a / 4 * V :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hα.le) (by norm_num)) hV
  have hR : (J - 1) * (M^2 * U) / (α * a) ≤ B * U := by
    calc
      _ ≤ m₀⁻¹ * (M^2 * U) / (α * a) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hα.le hapos.le)
        exact mul_le_mul_of_nonneg_right
          ((sub_le_self J zero_le_one).trans hab.2.2) (mul_nonneg (sq_nonneg M) hU)
      _ ≤ m₀⁻¹ * (M^2 * U) / (α * a₀) :=
        div_le_div_of_nonneg_left (mul_nonneg hinv.le (mul_nonneg (sq_nonneg M) hU))
          (mul_pos hα ha₀) (mul_le_mul_of_nonneg_left ha hα.le)
      _ = B * U := by dsimp [B]; ring
  exact ⟨hh.1, by dsimp [B]; positivity,
    hh.2.trans ((add_le_add hA le_rfl).trans (he.trans (add_le_add le_rfl hR)))⟩

/-- For the physical reference pair, the probability density and variance
tilt used in the tangent estimates are already normalized on each price fibre. -/
theorem tangent_physical_fibre_normalization (p v : ℝ × ℝ → ℝ)
    (cp : Continuous p) (cv : Continuous v) (hp : ∀ z, 0 < p z) (hv : ∀ z, 0 < v z) (x : ℝ) :
    let π := fun y => p (x,y) / marginal 1 p x
    let m := fun y => v (x,y) / classicalConditionalMoment 1 p v x
    (∀ y, 0 < π y) ∧ (∀ y, 0 < m y) ∧
      (∫ y in (0 : ℝ)..1, π y) = 1 ∧ (∫ y in (0 : ℝ)..1, π y * m y) = 1 := by
  intro π m
  let q := marginal 1 p x
  let A := marginal 1 (fun z => v z * p z) x
  have intc (F : ℝ × ℝ → ℝ) (cF : Continuous F) (hF : ∀ z, 0 < F z) :
      0 < marginal 1 F x := by
    have h := positive_period_integral (fun y => F (x,y)) 1 zero_lt_one
      (cF.comp (continuous_const.prodMk continuous_id)) (fun y => hF (x,y))
    simpa only [marginal, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc] using h
  have hq : 0 < q := intc p cp hp
  have hA : 0 < A := intc _ (cv.mul cp) (fun z => mul_pos (hv z) (hp z))
  have hm : 0 < classicalConditionalMoment 1 p v x := div_pos hA hq
  refine ⟨fun y => div_pos (hp (x,y)) hq, fun y => div_pos (hv (x,y)) hm, ?_, ?_⟩
  · simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    change (∫ y in Icc (0 : ℝ) 1, p (x,y) / q) = 1
    rw [integral_div]
    change q / q = 1
    exact div_self hq.ne'
  · simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hprod (y : ℝ) : π y * m y = (v (x,y) * p (x,y)) / A := by
      change p (x,y) / q * (v (x,y) / (A / q)) = _
      field_simp [hq.ne', hA.ne']
    simp_rw [hprod, integral_div]
    change A / A = 1
    exact div_self hA.ne'

/-- The weighted-gradient pairing of the two principal currents is exactly
the integrated principal density after restoring the reference fibre weight. -/
theorem tangent_weighted_principal_current_eq (π m η ρ : ℝ → ℝ)
    (a D Ux Uy y : ℝ) (hπ : π y ≠ 0) :
    let C := tangentMixedCoefficient a m η ρ y
    (π y)⁻¹ * Ux * (a * m y / 2 * (Ux - π y * D) + C * Uy) +
      (π y)⁻¹ * Uy * (η y ^ 2 / 2 * Uy) =
      π y * tangentPrincipalDensity a m η ρ (fun _ => Ux / π y) (fun _ => Uy / π y) D y := by
  dsimp only [tangentPrincipalDensity]
  field_simp [hπ]

end DufetelleMath.MathematicalFinance
