/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPrincipalBound
import DufetelleMath.MathematicalFinance.CIRMovingVerticalFormDiagonal

/-! Price multipliers for a regular market surface at one time. Only
measurability and elliptic bounds enter the principal form. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

/-- Spatial data used in the principal estimate, at a single date. -/
structure CIRMovingSurfaceAt (a₀ a₁ r : ℝ) where
  a : ℝ → ℝ
  ρ : ℝ → ℝ
  positive : 0 < a₀
  gap : r < 1
  measurable_a : Measurable a
  measurable_ρ : Measurable ρ
  bounds : ∀ x, a₀ ≤ a x ∧ a x ≤ a₁
  correlation : ∀ x, |ρ x| ≤ r

namespace CIRMovingSurfaceAt

variable {a₀ a₁ r : ℝ} (s : CIRMovingSurfaceAt a₀ a₁ r)

include s in
theorem upper_pos : 0 < a₁ := s.positive.trans_le ((s.bounds 0).1.trans (s.bounds 0).2)

theorem half_bound (x : ℝ) : |s.a x/2| ≤ a₁/2 := by
  rw [abs_of_nonneg (div_nonneg (s.positive.le.trans (s.bounds x).1) (by norm_num))]
  exact div_le_div_of_nonneg_right (s.bounds x).2 (by norm_num)

theorem cross_bound (ξ x : ℝ) :
    |s.ρ x * Real.sqrt (s.a x) * ξ| ≤ Real.sqrt a₁ * |ξ| := by
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) ((s.correlation x).trans s.gap.le)).trans
      (Real.sqrt_le_sqrt (s.bounds x).2)) (abs_nonneg _)

theorem measurable_half {μ : Measure (ℝ × ℝ)} :
    AEStronglyMeasurable (fun z => s.a z.1/2) μ :=
  ((s.measurable_a.comp measurable_fst).div_const _).aestronglyMeasurable

theorem measurable_cross {μ : Measure (ℝ × ℝ)} (ξ : ℝ) :
    AEStronglyMeasurable (fun z => s.ρ z.1*Real.sqrt (s.a z.1)*ξ) μ :=
  (((s.measurable_ρ.comp measurable_fst).mul
    (s.measurable_a.comp measurable_fst).sqrt).mul_const ξ).aestronglyMeasurable

variable (μ : Measure (ℝ × ℝ))
local notation "H" => (Lp ℝ 2 μ : Type)

noncomputable def halfMap : H →L[ℝ] H :=
  boundedRealLpMultiplier s.measurable_half (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact s.half_bound z.1)

noncomputable def crossMap (ξ : ℝ) : H →L[ℝ] H :=
  boundedRealLpMultiplier (s.measurable_cross ξ) (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact s.cross_bound ξ z.1)

theorem halfMap_ae (f : H) :
    s.halfMap μ f =ᵐ[μ] fun z => s.a z.1/2 * f z :=
  boundedRealLpMultiplier_ae s.measurable_half
    (show ∀ᵐ z ∂μ, ‖s.a z.1/2‖ ≤ a₁/2 from ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact s.half_bound z.1) f

theorem crossMap_ae (ξ : ℝ) (f : H) :
    s.crossMap μ ξ f =ᵐ[μ] fun z => s.ρ z.1 * Real.sqrt (s.a z.1) * ξ * f z :=
  boundedRealLpMultiplier_ae (s.measurable_cross ξ)
    (show ∀ᵐ z ∂μ, ‖s.ρ z.1 * Real.sqrt (s.a z.1) * ξ‖ ≤ Real.sqrt a₁ * |ξ| from
      ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact s.cross_bound ξ z.1) f

theorem norm_crossMap_le (ξ : ℝ) : ‖s.crossMap μ ξ‖ ≤ Real.sqrt a₁ * |ξ| :=
  norm_boundedRealLpMultiplier_le (s.measurable_cross ξ) (by positivity)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact s.cross_bound ξ z.1)

end CIRMovingSurfaceAt

end DufetelleMath.MathematicalFinance
