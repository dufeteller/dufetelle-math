/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CriticalPairing

/-!
# The improved slope bound and its scaled decay at the critical exponent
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

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}

variable {C : ℝ} {n : ℕ}


def criticalSlope (P : Parameters) (G : Cylinder → ℝ) (C : ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  gain P C n * slopeField (gate n) G z

theorem Energy.critical_control (h : L.Energy .price .weighted G) (hc : 1 ≤ C)
    (hh : ∀ᵐ z ∂S.area, L.Critical C z) (hn : 0 < n)
    (hs : massConstant P C * step n^2 ≤ 1/2) :
    L.Control S (radius n) (criticalSlope P G C n) := by
  have ha := gate_measurable n
  have hp := fun y hy => (gate_bounds n (y := y) hy).1
  have hg := gain_nonneg P hc n
  have hi := h.gate_integrable S n
  refine ⟨measurable_const.mul (slopeField_measurable ha h.weak.measurable),
    fun _ => mul_nonneg hg (slopeField_nonneg hp _ _),hi.integral_prod_left.const_mul _,?_⟩
  let R (z : ℝ × ℝ) := L.Critical C z ∧ L.AtPrice G z ∧ L.validLine S G z.1 ∧
    Integrable (fun w : ℝ × ℝ => gate n w.2 * G ((z.1,w.1),w.2)^2) (S.space.prod ray)
  refine ⟨R,?_,?_⟩
  · exact hh.and ((h.at_price S).and (Measure.quasiMeasurePreserving_fst.ae
      ((h.valid S).and (price_slices hi))))
  intro t x u hx hu ax au
  obtain ⟨hv,he⟩ := validLine.increment_cost ax.2.2.1 hx.2 hu.2 ax.2.1 au.2.1 ha hp ax.2.2.2
  refine ((critical_contraction ax.1 au.1 hn hs hv).trans
    (mul_le_mul_of_nonneg_left he hg)).trans_eq ?_
  unfold criticalSlope
  rw [Strip.line_scale,mul_left_comm]

theorem Energy.critical_decay (h : L.Energy .price .weighted G) (S : Strip D) (B C : ℝ) :
    Tendsto (fun n => step n^4 * slopeBudget P S B (radius n) (criticalSlope P G C n))
      atTop (𝓝 0) := by
  have ht := (step_limit.pow 4).add (((h.gate_decay S).const_mul
    (18*C*(1+bonus P.ν)^2) |>.add (step_limit.mul_const
      (S.area.real univ * (1+bonus P.ν)))).const_mul (6*B))
  norm_num at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [slopeBudget,criticalSlope,integral_const_mul]
  unfold gain overhead radius
  have := step_pos n
  field_simp
end Limit

end Sequence

end
end LSV.Calibration.CIR
