/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassMoving

/-!
# The distributional evolution of each localised increment (68)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)

open Truncated (Expr)
open Chain (Pulse area tested)
variable {ι : Type} (s : ι → ℕ) (pick : ℕ → ι) (v : ℕ → ℝ) (a : ℕ)

variable {c d L : ℝ} {ψ η χ : Field}


theorem movingFlow_difference (hz : U.Values z) :
    U.massFlux R n i z = U.movingFlow R n (i+1) z - U.movingFlow R n i z := by
  rw [massFlux,← U.diffIncrement_value R n i U.flow hz]
  by_cases h : i = 0 <;> simp [diffIncrement,movingFlow,Truncated.Test.sub,
    Truncated.Test.constant,h]

theorem movingSource_difference (hz : U.Values z) :
    U.massSource R n i z = U.movingSource R n (i+1) z - U.movingSource R n i z := by
  rw [massSource,← U.diffIncrement_value R n i U.reaction hz]
  by_cases h : i = 0 <;> simp [diffIncrement,movingSource,Truncated.Test.sub,
    Truncated.Test.constant,h]
  ring

/-- Weak form of (68) with the normalised density, flux and source of (71), (73), (74).
The same price density multiplies the three fields. -/
theorem estimate_sixty_eight (H : Interior D c d) (hw : Integrable U.burden U.law)
    (T : Pulse c d K L ψ η χ) :
    let a := fun z => U.F.q.q z * tested ψ η χ (U.increment R n i)
      (U.massFlux R n i) (U.massSource R n i) z
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 := by
  obtain ⟨hl,he⟩ := U.moving_balance R n i H hw T
  obtain ⟨hl',he'⟩ := U.moving_balance R n (i+1) H hw T
  have hh : (fun z => U.F.q.q z * tested ψ η χ (U.increment R n i)
      (U.massFlux R n i) (U.massSource R n i) z) =ᵐ[area c d]
      fun z => U.movingAction R n (i+1) ψ η χ z - U.movingAction R n i ψ η χ z := by
    filter_upwards [U.local_ae H U.paid_values] with z hz
    unfold movingAction tested increment
    rw [U.movingFlow_difference R n i hz,U.movingSource_difference R n i hz]
    ring
  refine ⟨(hl'.sub hl).congr hh.symm,?_⟩
  rw [integral_congr_ae hh,integral_sub hl' hl,he,he',sub_zero]
end Quadratic.Construction
end
end LSV.Calibration.CIR
