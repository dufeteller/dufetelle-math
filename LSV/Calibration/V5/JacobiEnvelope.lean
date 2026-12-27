/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiGenerator

/-!
# An exponential envelope for both boundary singularities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace Jacobi

variable (H : Inputs) {t x y z p q : ℝ}


def expense (p c z : ℝ) :=
  |c*loss p z| + |first p z| + |second p z|

theorem expense_dom (hp : 0 < p) (c : ℝ) : Dom p (expense p c) := by
  have ha : Dom p (fun z => c * loss p z) := (Dom.power hp _).scale c
  have hb : Dom p (first p) := (Dom.power hp _).scale (-p)
  have hc : Dom p (second p) := (Dom.power hp _).scale (p*(p+1))
  exact (ha.abs.add hb.abs).add hc.abs

theorem expense_le (hp : 0 < p) (c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Ioc 0 (width H), ∀ u : ℝ, z^(-p) ≤ u →
      expense p c z ≤ B*exp u := by
  obtain ⟨A,hA,h⟩ := expense_dom hp c
  refine ⟨A*exp (width H),by positivity,?_⟩
  intro z hz u hu
  rw [mul_assoc, ← exp_add]
  exact (le_abs_self _).trans ((h _ hz.1).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add hz.2 hu)) hA.le))

namespace Orders
variable {H} (O : Orders H)

theorem envelope : ∃ A : ℝ, 0 < A ∧ ∀ y ∈ I H,
    1+O.budget y+O.U y+|O.Uy y|+|O.Uyy y| ≤ A*exp (O.U y) := by
  obtain ⟨A,hA,ha⟩ := expense_le H O.hp O.c
  obtain ⟨B,hB,hb⟩ := expense_le H O.hq O.e
  refine ⟨A+B+2,by positivity,fun y hy => ?_⟩
  have hl := ha (L H y) ⟨lower H hy, by linarith [sum H y,upper H hy]⟩ _ (O.left_le hy)
  have hr := hb (R H y) ⟨upper H hy, by linarith [sum H y,lower H hy]⟩ _ (O.right_le hy)
  unfold expense at hl hr
  unfold budget Uy Uyy
  linarith only [hl,hr,add_one_le_exp (O.U y),le_abs_self (O.c*loss O.p (L H y)),
    le_abs_self (O.e*loss O.q (R H y)),abs_sub (first O.p (L H y)) (first O.q (R H y)),
    abs_add_le (second O.p (L H y)) (second O.q (R H y))]

end Orders

end Jacobi


end
end LSV.Calibration.V5
