/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.BanachNormalizedNonlinearSource
import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeOperators
import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeFractionalPowers

/-! The normalized four-term periodic nonlinear source and its Section 5 norm bound. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

/-- The factorized coefficients of the periodic source under the
relative perturbations of local variance, factor variance, marginal
density and marginal moment, in that order. -/
noncomputable def periodicNormalizedPriceCoefficients (c sqrtc : Z (hT := hT) (s := s))
    (x : Fin 4 → Z (hT := hT) (s := s)) : Z (hT := hT) (s := s) × Z (hT := hT) (s := s) :=
  BanachLSV.normalizedPriceCoefficients (𝕂 := ℝ) c sqrtc x

/-- The four terms of the periodic nonlinear spatial source in
equation (1), with the price coefficients in normalized form. -/
noncomputable def periodicNormalizedNonlinearSource
    (p ρ η b c sqrtc : Z (hT := hT) (s := s)) (x : Fin 4 → Z (hT := hT) (s := s)) : Y T s :=
  BanachLSV.normalizedNonlinearSource (periodicTimeAlgebraSourceOperator (hT := hT) (s := s)) p ρ η b c sqrtc x

set_option maxHeartbeats 2100000 in
/-- Each normalized price coefficient delivers the four-factor norm
budget of Section 5 without an adjustment to the source norm. -/
theorem norm_periodicNormalizedPriceCoefficients_le (c sqrtc : Z (hT := hT) (s := s))
    (x : Fin 4 → Z (hT := hT) (s := s)) (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let Q := ‖(1 : Z (hT := hT) (s := s))‖ + 2
    ‖(periodicNormalizedPriceCoefficients c sqrtc x).1‖ ≤ ‖c‖ * Q^4 ∧
      ‖(periodicNormalizedPriceCoefficients c sqrtc x).2‖ ≤ ‖sqrtc‖ * Q^4 :=
  BanachLSV.norm_normalizedPriceCoefficients_le (𝕂 := ℝ) c sqrtc x hx

set_option maxHeartbeats 2300000 in
/-- The normalized source has the coefficient bound of Section 5,
with the spatial operator factor equal to one for the present norms. -/
theorem norm_periodicNormalizedNonlinearSource_le
    (p ρ η b c sqrtc : Z (hT := hT) (s := s)) (x : Fin 4 → Z (hT := hT) (s := s))
    (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let Q := ‖(1 : Z (hT := hT) (s := s))‖ + 2
    ‖periodicNormalizedNonlinearSource p ρ η b c sqrtc x‖ ≤
      ‖p‖ * (Q^4 * (‖c‖ + ‖ρ‖ * ‖η‖ * ‖sqrtc‖) + ‖η‖^2 + ‖b‖) :=
  BanachLSV.norm_normalizedNonlinearSource_le (periodicTimeAlgebraSourceOperator (hT := hT) (s := s))
    (norm_periodicTimeAlgebraSourceOperator_le (hT := hT) (s := s)) p ρ η b c sqrtc x hx

/-- The conservative reference-data expression for the nonlinear
source in Section 5, in the chosen graph norms. -/
noncomputable def periodicNonlinearSourceReferenceBound
    (p ρ η b c sqrtc : Z (hT := hT) (s := s)) : ℝ :=
  BanachLSV.nonlinearSourceReferenceBound p ρ η b c sqrtc

set_option maxHeartbeats 2300000 in
/-- The norm bound expressed using the unperturbed reference fields.
The relative price factors obey the half-ball conditions. -/
theorem norm_periodicNormalizedNonlinearSource_le_reference
    (p ρ η b c sqrtc p' ρ' η' b' : Z (hT := hT) (s := s))
    (x : Fin 4 → Z (hT := hT) (s := s))
    (hx : ∀ i, ‖x i‖ ≤ 1/2)
    (hp : ‖p' - p‖ ≤ 1) (hρ : ‖ρ' - ρ‖ ≤ 1) (hη : ‖η' - η‖ ≤ 1) (hb : ‖b' - b‖ ≤ 1) :
    ‖periodicNormalizedNonlinearSource p' ρ' η' b' c sqrtc x‖ ≤
      periodicNonlinearSourceReferenceBound p ρ η b c sqrtc :=
  BanachLSV.norm_normalizedNonlinearSource_le_reference (periodicTimeAlgebraSourceOperator (hT := hT) (s := s))
    (norm_periodicTimeAlgebraSourceOperator_le (hT := hT) (s := s)) p ρ η b c sqrtc p' ρ' η' b' x hx hp hρ hη hb

end DufetelleMath.MathematicalFinance
