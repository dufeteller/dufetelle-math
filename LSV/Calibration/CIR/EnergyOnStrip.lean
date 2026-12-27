/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PhysicalFibre

/-!
# Removing the reference price density on a compact strip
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}


def expense (i : Axis) (P : Parameters) (m : Mode) (G : Cylinder → ℝ) (z : Cylinder) :=
  4*i.cost P m z.2 * G z^2

theorem expense_measurable (P : Parameters) (m : Mode) (i : Axis)
    (hm : Measurable G) : Measurable (expense i P m G) := by
  have hw : Measurable m.w := by cases m <;> unfold Mode.w <;> fun_prop
  unfold expense
  cases i <;> simp only [Axis.cost] <;> fun_prop

variable {L}
theorem Energy.expense_strip (h : L.Energy i m G) (S : Strip D) :
    Integrable (expense i P m G) (S.area.prod ray) := by
  obtain ⟨l,b,hl,_,hprice⟩ := S.prices F
  have hm : S.area.prod ray ≤ (D.model P).cylinder.restrict {z : Cylinder | S.δ ≤ z.1.1} := by
    rw [← S.restrict_base P,← Measure.restrict_univ (μ := ray),Measure.prod_restrict]
    exact Measure.restrict_mono (fun _ hw => hw.1.1.1) le_rfl
  have hi := (show Integrable _ ((D.model P).cylinder.restrict {z : Cylinder | S.δ ≤ z.1.1}) from
    h.bound S.δ S.start).mono_measure hm
  refine (hi.div_const l).mono' (expense_measurable P m i h.weak.measurable).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.ae,
    Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ y ∂ray, 0 < y from
      ae_restrict_mem measurableSet_Ioi)] with z hz hy
  have hp : 0 ≤ expense i P m G z :=
    mul_nonneg (mul_nonneg (by norm_num) (i.cost_pos P m hy).le) (sq_nonneg _)
  rw [Real.norm_of_nonneg hp,le_div_iff₀ hl]
  refine (mul_le_mul_of_nonneg_left (hprice _ hz).1 hp).trans_eq ?_
  unfold expense
  ring

theorem Energy.plain_vertical (h : L.Energy .factor .plain G) (S : Strip D) :
    Integrable (fun z => 4*z.2^P.ν*G z^2) (S.area.prod ray) := by
  refine (h.expense_strip S).congr (ae_of_all _ fun z => ?_)
  simp [expense,Axis.cost,Mode.w]

theorem Energy.price_square (h : L.Energy .price m G) (S : Strip D) :
    Integrable (fun z => m.w z.2*G z^2) (S.area.prod ray) := by
  refine ((h.expense_strip S).div_const 4).congr (ae_of_all _ fun z => ?_)
  change 4*m.w z.2*G z^2/4 = _
  ring

end Limit

end Sequence

end
end LSV.Calibration.CIR
