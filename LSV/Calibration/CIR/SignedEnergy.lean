/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedTail
import LSV.Calibration.CIR.EnergyOnStrip

/-!
# The two sectional energies and the total N of the dynamic criterion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open V5.Parabolic (Field)

open Physical

namespace Limit
variable {F} (L : F.Limit)


structure Gradients (L : F.Limit) where
  G : Axis → Cylinder → ℝ
  weak : ∀ i : Axis, i.Weak D P (L.root i) (G i)
  finite : ∀ i : Axis, Integrable (fun z => i.weight P F.q.q F.m .plain z * G i z^2)
    (D.model P).cylinder

namespace Gradients
variable {L} (E : L.Gradients)

def row (i : Axis) (z : ℝ × ℝ) :=
  ∫ y, expense i P .plain (E.G i) (z,y) ∂ray

def N : ℝ := 1 + ∫ z, E.row .price z + E.row .factor z ∂F.paid

theorem row_meas (i : Axis) : Measurable (E.row i) :=
  (expense_measurable P .plain i (E.weak i).measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem row_positive (i : Axis) (z : ℝ × ℝ) : 0 ≤ E.row i z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (mul_nonneg (by norm_num) (i.cost_pos P .plain hy).le) (sq_nonneg _)

theorem one_le : 1 ≤ E.N :=
  le_add_of_nonneg_right (integral_nonneg fun z =>
    add_nonneg (E.row_positive _ z) (E.row_positive _ z))

theorem row_integral (i : Axis) :
    Integrable (E.row i) F.paid ∧ (∫ z, E.row i z ∂F.paid) =
      ∫ z, i.weight P F.q.q F.m .plain z * E.G i z^2 ∂(D.model P).cylinder := by
  let f := fun z => i.weight P F.q.q F.m .plain z * E.G i z^2
  have hi : Integrable f (D.model P).cylinder := E.finite i
  have he (z : ℝ × ℝ) : F.q.q z*(z.1^F.m*E.row i z) = ∫ y, f (z,y) ∂ray := by
    rw [row,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only [expense,f,Axis.weight]
    ring
  rw [(F.paid_transfer _).1,(F.paid_transfer _).2,prices,
    (Fisher.density_transfer F.q F.equation.1 _).1,
    (Fisher.density_transfer F.q F.equation.1 _).2,← base_plane D P]
  simp_rw [he]
  exact ⟨hi.integral_prod_left,(integral_prod f hi).symm⟩

end Gradients

end Limit

end Sequence

end
end LSV.Calibration.CIR
