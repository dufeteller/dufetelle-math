/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.BandCoefficients
import LSV.Interval.BrownianDrivers

/-!
# The stochastic equation on the canonical space

The two Brownian motions use the same filtration and probability
measure. The correlation is specified by the compensated product,
and both integral equations hold simultaneously at every time.
The coefficients in the statement are the original Borel functions.
-/

open ProbabilityTheory
open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

abbrev natural (d : Model) (L : ProbabilityMeasure (Paths d.T)) :=
  relativeCompletedFiltration (L : Measure (Paths d.T)) (planarNaturalPathFiltration d.T)

abbrev Signal (T : ℝ) := Paths T → C(Icc (0:ℝ) T,ℝ)

def along (d : Model) (g : Point → ℝ) (s : ℝ) (z : Paths d.T) :=
  g (s,z (scalarTimeClamp d.T d.T_pos.le s))

theorem along_measurable (d : Model) {g : Point → ℝ} (hg : Measurable g) :
    Measurable (fun w : ℝ × Paths d.T => along d g w.1 w.2) :=
  hg.comp (InteriorEquation.PathLaw.sample_measurable d)

theorem state_adapted (d : Model) (L : ProbabilityMeasure (Paths d.T)) :
    StronglyAdapted (natural d L) (fun t (z : Paths d.T) => z t) := by
  have hn : StronglyAdapted (planarNaturalPathFiltration d.T)
      (fun t (z : Paths d.T) => z t) :=
    Filtration.stronglyAdapted_natural (fun t =>
      (by fun_prop : Continuous (fun z : Paths d.T => z t)).stronglyMeasurable)
  exact fun t => (hn t).mono (le_relativeCompletedFiltration _ _ t)

structure WeakSDE (d : Model) (p : Cylinder → ℝ) (L : ProbabilityMeasure (Paths d.T)) where
  W : Signal d.T
  B : Signal d.T
  priceIntegral : Signal d.T
  factorIntegral : Signal d.T
  adapted : StronglyAdapted (natural d L) (fun t (z : Paths d.T) => z t)
  integrable : ∀ᵐ z ∂(L : Measure (Paths d.T)),
    IntegrableOn (fun s => along d (d.variance p) s z) (Ioc 0 d.T) ∧
    IntegrableOn (fun s => along d d.b s z) (Ioc 0 d.T) ∧
    IntegrableOn (fun s => (along d d.eta s z)^2) (Ioc 0 d.T)
  priceBrownian : FiniteHorizonBrownian d.T d.T_pos.le (L : Measure _)
    (natural d L) (fun t z => W z t)
  factorBrownian : FiniteHorizonBrownian d.T d.T_pos.le (L : Measure _)
    (natural d L) (fun t z => B z t)
  correlation : Martingale (fun t z => W z t * B z t -
    planarPathCoefficientIntegral d.rho d.T d.T_pos.le t.val z)
    (natural d L) (L : Measure _)
  priceIto : (pathHorizon d.T).IsContinuousLocalUnitClockItoIntegral d.T_pos.le
    (L : Measure _) (natural d L) (fun t z => W z t)
    (along d (fun w => Real.sqrt (d.variance p w))) priceIntegral
  factorIto : (pathHorizon d.T).IsContinuousLocalUnitClockItoIntegral d.T_pos.le
    (L : Measure _) (natural d L) (fun t z => B z t) (along d d.eta) factorIntegral
  equations : ∀ᵐ z ∂(L : Measure (Paths d.T)), ∀ t : Icc (0:ℝ) d.T,
    (z t).1 = (z (origin d)).1 -
      planarPathCoefficientIntegral (d.variance p) d.T d.T_pos.le t.val z / 2 + priceIntegral z t ∧
    (z t).2 = (z (origin d)).2 +
      planarPathCoefficientIntegral d.b d.T d.T_pos.le t.val z + factorIntegral z t

namespace InteriorEquation
variable (h : InteriorEquation P μ Q p C)

theorem price_compensated (t : Icc (0:ℝ) d.T) (z : Paths d.T) :
    h.field.pathCompensated d.T d.T_pos.le 0 t z =
      (z t).1 - (z (origin d)).1 +
        planarPathCoefficientIntegral (d.variance p) d.T d.T_pos.le t.val z / 2 := by
  simp only [PlanarCoefficientField.pathCompensated,planarPathCoordinate,field,origin,
    Matrix.cons_val_zero,ite_true,planarPathCoefficientIntegral,integral_div,integral_neg]
  ring

theorem band_compensated (i : Fin 2) (t : Icc (0:ℝ) d.T) {z : Paths d.T}
    (hz : ∀ r, (z r).2 ∈ d.I) :
    h.bandField.pathCompensated d.T d.T_pos.le i t z =
      h.field.pathCompensated d.T d.T_pos.le i t z := by
  unfold PlanarCoefficientField.pathCompensated
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  simp only [bandField,Function.comp_apply,d.anchored_eq
    (w := (r,z (scalarTimeClamp d.T d.T_pos.le r))) (hz _)]

end InteriorEquation
end
end LSV.Interval
