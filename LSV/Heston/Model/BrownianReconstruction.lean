/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.MartingaleProblem
import LSV.Heston.Model.PhysicalCoefficients

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

open HestonPreparation CommonDensityPathLimit

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))}

/-- The physical field has the original coefficients at every positive state. -/
theorem CommonDensityPathLimit.original_physical_coefficients
    (C : CommonDensityPathLimit A P μ hpos hprice)
    (w : ℝ × (ℝ × ℝ)) (ht : w.1 ∈ Icc 0 A.T) (hy : 0 < w.2.2) :
    let a := A.a (w.1,w.2.1)*w.2.2/C.M (w.1,w.2.1)
    let c := C.physicalCoefficients
    c.drift 0 w = -a/2 ∧ c.drift 1 w = P.kappa*(P.theta-w.2.2) ∧
      Real.sqrt (c.covariance 0 w) = Real.sqrt a ∧
      Real.sqrt (c.covariance 2 w) = P.xi*Real.sqrt w.2.2 := by
  intro a c
  have ha := physicalField_actual_variance (regularized_coefficients A P 0) C.M
    w.1 w.2.1 w.2.2 ht hy
  exact ⟨congrArg (fun z : ℝ => -z/2) ha,
    congrArg (fun z : ℝ => P.kappa*(P.theta-z)) (repairFactor_eq _ hy),
    congrArg Real.sqrt ha, physicalField_factor_sqrt _ _ P.xi_pos hy⟩

/-- Reconstruct the two Brownian drivers and their original integrals on the
physical image of the same selected path law. -/
theorem physical_brownian_reconstruction
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C) :
    let d := regularized_coefficients A P 0
    let Q := (C.physicalLaw : Measure (Path A.T))
    let ℱ := completedNatural A.T C.physicalLaw
    let c := C.physicalCoefficients
    ∃ W B I J : Path A.T → C(Icc (0 : ℝ) A.T, ℝ),
      FiniteHorizonBrownian A.T A.T_pos.le Q ℱ (fun t u => W u t) ∧
      FiniteHorizonBrownian A.T A.T_pos.le Q ℱ (fun t u => B u t) ∧
      Martingale (fun t u => W u t * B u t - d.bracketDensityPrimitive
        (d.progressiveRealExtension A.T_pos.le (fun _ _ => P.rho)) t u) ℱ Q ∧
      d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le Q ℱ (fun t u => W u t)
        (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (covProcess d c 0 t u))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le Q ℱ (fun t u => B u t)
        (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (covProcess d c 2 t u))) J ∧
      (∀ᵐ u ∂Q, ∀ t : Icc (0 : ℝ) A.T, 0 < (u t).2 ∧
        I u t = c.pathCompensated A.T A.T_pos.le 0 t u ∧
        J u t = c.pathCompensated A.T A.T_pos.le 1 t u) := by
  intro d Q ℱ c
  let : Fact ((0 : ℝ) ≤ d.T) := ⟨A.T_pos.le⟩
  have h := completed_physical_coefficients C L
  exact physical_sde_from_compact_problem d A.T_pos P.kappa P.theta P.xi P.rho P.xi_pos P.rho_bound
    C.M C.M_measurable C.M_positive C.physicalLaw h.2.2.1 h.2.2.2.1
    (physical_limit_martingale_problem C L) (physicalPath_map_positive A.T C.pathLaw)

end
end LSV.Heston
