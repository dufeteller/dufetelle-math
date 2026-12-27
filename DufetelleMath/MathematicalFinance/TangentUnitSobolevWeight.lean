/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherSobolevWeight
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators

/-! Canonical multiplication by smooth coefficients on the unit-periodic Sobolev graphs. -/

open MeasureTheory Set LSV LSV.CommonMarginal

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev unitMeasure : Measure (ℝ × ℝ) := (cellMeasure 1).prod (cellMeasure 1)
local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩
private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev Weight := BoundedContinuousFunction (ℝ × ℝ) ℝ
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- Spatial price differentiation of a smooth periodic coefficient. -/
def smoothPeriodicPriceDerivative (g : Smooth) : Smooth :=
  ⟨partialX g.val, smooth_partialX _ g.prop.1, periodicXY_partialX _ 1 1 g.prop.1 g.prop.2⟩

/-- Spatial factor differentiation of a smooth periodic coefficient. -/
def smoothPeriodicFactorDerivative (g : Smooth) : Smooth :=
  ⟨partialY g.val, smooth_partialY _ g.prop.1, periodicXY_partialY _ 1 1 g.prop.1 g.prop.2⟩

private def smoothMultiplierCoefficients (s : ℕ) (g : Smooth) (α : PeriodicDerivativeIndex s) : Weight :=
  unitRectangleExtension ⟨fun z => mixedPartial (α.val.1.val,α.val.2.val) g.val z.val,
    (mixedPartial_smooth _ _ g.prop.1).continuous.comp continuous_subtype_val⟩

private theorem unitRectangle_ae : ∀ᵐ z ∂unitMeasure, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hh : ∀ᵐ y ∂cellMeasure 1, y ∈ Icc (0 : ℝ) 1 := by
    simpa only [cellMeasure, inv_one, ENNReal.ofReal_one, one_smul] using
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc)
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    (hh.mono fun x hx => hh.mono fun y hy => ⟨hx,hy⟩)

private theorem smoothMultiplierCoefficients_ae (s : ℕ) (g : Smooth) (α : PeriodicDerivativeIndex s) :
    (smoothMultiplierCoefficients s g α : ℝ × ℝ → ℝ) =ᵐ[unitMeasure]
      mixedPartial (α.val.1.val,α.val.2.val) g.val :=
  unitRectangle_ae.mono fun z hz => unitRectangleExtension_apply _ z hz

/-- Multiplication by a smooth unit-periodic field, using its derivative
values on the closed cell, is a bounded operator on the full jet graph. -/
def periodicUnitSobolevMultiplier (s : ℕ) (g : Smooth) : H s →L[ℝ] H s :=
  periodicHigherSobolevWeight (smoothMultiplierCoefficients s g) g (smoothMultiplierCoefficients_ae s g)

/-- Joint continuity of the derivative values on the unit rectangle gives
operator-norm continuity of the smooth multiplication on the spatial graph. -/
theorem continuous_periodicUnitSobolevMultiplier {P : Type*} [TopologicalSpace P]
    (s : ℕ) (g : P → Smooth)
    (hc : ∀ α : PeriodicDerivativeIndex s, Continuous (fun w : P × Cell =>
      mixedPartial (α.val.1.val,α.val.2.val) (g w.1).val w.2.val)) :
    Continuous (fun p => periodicUnitSobolevMultiplier s (g p)) := by
  let f (α : PeriodicDerivativeIndex s) : C(P × Cell, ℝ) :=
    ⟨fun w => mixedPartial (α.val.1.val,α.val.2.val) (g w.1).val w.2.val, hc α⟩
  apply continuous_periodicHigherSobolevWeight (fun p => smoothMultiplierCoefficients s (g p)) _ g
    (fun p => smoothMultiplierCoefficients_ae s (g p))
  exact continuous_pi fun α => unitRectangleExtension.continuous.comp (f α).curry.continuous

theorem periodicUnitSobolevMultiplier_on_smooth (s : ℕ) (g u : Smooth) :
    periodicUnitSobolevMultiplier s g (smoothPeriodicHigherSobolevLinearMap 1 1 s u) =
      smoothPeriodicHigherSobolevLinearMap 1 1 s
        ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩ :=
  periodicHigherSobolevWeight_on_smooth _ g u (smoothMultiplierCoefficients_ae s g)

theorem periodicUnitSobolevMultiplier_commutes_restrict {r s : ℕ} (h : r ≤ s) (g : Smooth) :
    (periodicSobolevHnRestrict 1 1 h).comp (periodicUnitSobolevMultiplier s g) =
      (periodicUnitSobolevMultiplier r g).comp (periodicSobolevHnRestrict 1 1 h) :=
  periodicHigherSobolevWeight_commutes_restrict h g _ _
    (smoothMultiplierCoefficients_ae s g) (smoothMultiplierCoefficients_ae r g)

theorem periodicUnitSobolevMultiplier_dx_commutator (s : ℕ) (g : Smooth) :
    (periodicSobolevHnDx 1 1 s).comp (periodicUnitSobolevMultiplier (s + 1) g) =
      (periodicUnitSobolevMultiplier s g).comp (periodicSobolevHnDx 1 1 s) +
        (periodicUnitSobolevMultiplier s (smoothPeriodicPriceDerivative g)).comp
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ s)) :=
  periodicHigherSobolevWeight_dx_commutator _ _ _ g (smoothMultiplierCoefficients_ae (s + 1) g)
    (smoothMultiplierCoefficients_ae s g) (smoothMultiplierCoefficients_ae s (smoothPeriodicPriceDerivative g))

theorem periodicUnitSobolevMultiplier_dy_commutator (s : ℕ) (g : Smooth) :
    (periodicSobolevHnDy 1 1 s).comp (periodicUnitSobolevMultiplier (s + 1) g) =
      (periodicUnitSobolevMultiplier s g).comp (periodicSobolevHnDy 1 1 s) +
        (periodicUnitSobolevMultiplier s (smoothPeriodicFactorDerivative g)).comp
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ s)) :=
  periodicHigherSobolevWeight_dy_commutator _ _ _ g (smoothMultiplierCoefficients_ae (s + 1) g)
    (smoothMultiplierCoefficients_ae s g) (smoothMultiplierCoefficients_ae s (smoothPeriodicFactorDerivative g))

end
end DufetelleMath.MathematicalFinance
