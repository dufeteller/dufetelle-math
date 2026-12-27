/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LinearConstruction

/-!
# The factor confinement cost is independent of the regularized price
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


def expenseAt (reg : Regime) (z : Cylinder) := |reg.potential.U z.2|

theorem price_independent {D' : Market} {m' : ℕ} {reg' : Regime}
    (V : Construction D' P μ m' reg') {t : ℝ} (ht : t ∈ Ioc 0 D.T) (ht' : t ∈ Ioc 0 D'.T) :
    (U.h.ν t : Measure (ℝ × ℝ)).map Prod.snd = (V.h.ν t : Measure (ℝ × ℝ)).map Prod.snd :=
  (U.solution.factor_transition U.core ht).marginal_unique
    (V.solution.factor_transition V.core ht')

theorem expense_eq : expenseAt reg = U.F.weight := by
  funext z
  rw [expenseAt,Sequence.weight,U.confinement]

theorem expense_int : Integrable (fun z => expenseAt reg z*U.h.p z) (D.model P).cylinder :=
  U.expense_eq.symm ▸ U.h.weight_budget.1

theorem expense_slice : ∀ᵐ t ∂(D.model P).clock,
    (D.model P).spatialMass (fun z => expenseAt reg z*U.h.p z) t =
      ∫ y, |reg.potential.U y| ∂(U.h.ν t : Measure (ℝ × ℝ)).map Prod.snd := by
  filter_upwards [U.h.slices] with t ht
  have hp := Model.slice_measurable U.h.measurable t
  have hn (z) : 0 ≤ Model.slice U.h.p t z := U.h.nonnegative _
  rw [integral_map measurable_snd.aemeasurable (show Measurable (fun y => |reg.potential.U y|) from reg.potential.measurable.norm).aestronglyMeasurable,
    ht,Model.sliceLaw,integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hn)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem common_bound {D' : Market} {m' : ℕ} (V : Construction D' P μ m' reg)
    (ht : D.T = D'.T) :
    (∫ z, expenseAt reg z*U.h.p z ∂(D.model P).cylinder) ≤ V.F.totalBudget := by
  have he : (D.model P).clock = (D'.model P).clock := by
    change volume.restrict (Icc 0 D.T) = volume.restrict (Icc 0 D'.T)
    rw [ht]
  have hv := V.h.weight_budget.2
  rw [← V.expense_eq,← (D'.model P).spatial_mass_integral V.expense_int |>.2] at hv
  rw [← (D.model P).spatial_mass_integral U.expense_int |>.2,he]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
  have hu := U.expense_slice
  rw [he] at hu
  filter_upwards [hu,V.expense_slice,(D'.model P).ae_clock] with t h₁ h₂ h₃
  have ht' : t ∈ Ioc 0 D.T := by rw [ht]; exact h₃
  rw [h₁,h₂,U.price_independent V ht' h₃]

end Quadratic.Construction
end
end LSV.Calibration.CIR
