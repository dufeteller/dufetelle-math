import LSV.ActualCalibratedFlux
import LSV.MarginalConvergence
import Foundations.MeasureTheory.CalibratedMass

/-! Compatibility of the abstract mass identities with the plane construction. -/

open MeasureTheory

namespace LSV

/-- Compatibility of the generic product-space flux with the previously
verified plane definition. -/
theorem product_flux_eq_actual (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ) :
    Calibration.flux (ν := volume) p V q = actualCalibratedFlux p V q := rfl
end LSV
