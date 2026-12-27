/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarWeakUniquenessL2
import LSV.StrongExistence.ScalarOccupationWithDrift
import LSV.ScalarOccupationDensitySlices

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV

/-- Scalar forward uniqueness for bounded Borel drift and bounded,
uniformly elliptic Borel variance. The occupation estimates follow from
the equations, with arbitrary initial probability laws. -/
theorem scalar_fokkerPlanck_with_drift_probability_curve_unique
    (q r : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hr : Continuous r)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    {T amin amax B : ℝ} (hT : 0 < T) (hmin : 0 < amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T)
    (her : HasScalarWeakEquationWithDrift r a b T)
    (hzero : q 0 = r 0) : ∀ t ∈ Icc 0 T, q t = r t := by
  obtain ⟨p,hp,hp0,_,hp₂,hpd,_⟩ :=
    scalar_curve_occupation_with_drift_exists_L2_density q hq a b ha hb T amin amax B hT hmin hAB heq
  obtain ⟨w,hw,hw0,_,hw₂,hwd,_⟩ :=
    scalar_curve_occupation_with_drift_exists_L2_density r hr a b ha hb T amin amax B hT hmin hAB her
  have hps := scalarCurveOccupation_l2_density_slices T q hq p hp hp₂ (ae_of_all _ hp0) hpd
  have hws := scalarCurveOccupation_l2_density_slices T r hr w hw hw₂ (ae_of_all _ hw0) hwd
  exact scalar_weak_uniqueness_with_drift_L2 q r hq hr a b p w ha hb hp hw hp0 hw0 hmin hAB heq her
    (hps.mono (fun _ h => ⟨h.2.1,h.2.2.2.1⟩)) (hws.mono (fun _ h => ⟨h.2.1,h.2.2.2.1⟩))
    (hps.mono (fun _ h => h.2.2.2.2.symm)) (hws.mono (fun _ h => h.2.2.2.2.symm))
    hp₂ hw₂ hzero

end LSV
