/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDifferentials

/-!
# Pointwise and averaged determinant inequalities for the CIR matrix
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}

open ProbabilityTheory
variable {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


omit [IsMarkovKernel Q]

theorem U_pos (hp : J.good p) (z : Cell) : 0 ≤ W.U n p z :=
  mul_nonneg (mul_nonneg (mul_nonneg hp.1.1.le (W.weight_range _).1) (ep ..)) (jp ..)

theorem A_pos (hp : J.good p) (z : Cell) : 0 ≤ W.A n p z :=
  mul_nonneg (mul_nonneg (mul_nonneg hp.1.1.le (W.weight_range _).1) (kp ..)) (jp ..)

theorem V_pos (hp : J.good p) (z : Cell) : 0 ≤ W.V J n p z :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.1.1.le (J.an hp))
    (W.weight_range _).1) (kp ..)) (jp ..)

theorem compare (hp : J.good p) (z : Cell) :
    W.density J n p z ^ 2 = W.A n p z * W.V J n p z := by
  unfold density mass product A V base k j view
  simp only [mul_pow,sq_sqrt (J.an hp)]
  ring

theorem mixed (hp : J.good p) (z : Cell) :
    W.G J n p z ^ 2 ≤ W.A n p z * (D.cap^2*W.V J n p z) := by
  unfold G A V base
  convert mul_le_mul_of_nonneg_right (J.corr hp)
    (sq_nonneg (p.1 * W.weight p.2*k n p z*j P n p z)) using 1 <;> ring

theorem compare_avg (h : Day J Q K t) (z : Cell) :
    avg Q (W.density J n) (t,z)^2 ≤ avg Q (W.A n) (t,z)*avg Q (W.V J n) (t,z) := by
  simpa only [one_mul] using square_avg (K := 1) (z := z) (W.dA J n)
    (W.dV J n) (W.ddensity J n) h.int (h.good.mono fun b hp => by
      rw [one_mul]
      exact ⟨W.A_pos J n hp z,W.V_pos J n hp z,(W.compare J n hp z).le⟩)

theorem mixed_avg (h : Day J Q K t) (z : Cell) :
    avg Q (W.G J n) (t,z)^2 ≤ (1-2*gap D)^2*(avg Q (W.A n) (t,z)*avg Q (W.V J n) (t,z)) := by
  rw [gap_eq,mul_left_comm]
  exact square_avg (W.dA J n) (W.dV J n) (W.dG J n) h.int (h.good.mono fun b hp =>
    ⟨W.A_pos J n hp z,mul_nonneg (sq_nonneg _) (W.V_pos J n hp z),W.mixed J n hp z⟩)

theorem extra_pos {C : ℝ} (hc : 0 ≤ C) (P : Parameters) (p : Point) (z : Cell) :
    0 ≤ extra J n P C p z :=
  mul_nonneg (mul_nonneg hc (J.rp p)) (jp ..)

theorem residual_avg :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {t K : ℝ}, Day J Q K t → ∀ z,
      avg Q (W.residual J n) (t,z)^2 ≤
        gap D*avg Q (W.U n) (t,z)*avg Q (extra J n P C) (t,z) := by
  obtain ⟨C,hc,hC⟩ := W.residual_bound J
  refine ⟨C,hc,fun n t K h z => ?_⟩
  rw [mul_comm (gap D),mul_assoc]
  exact square_avg (W.dU J n) (dextra J n P C) (W.dres J n) h.int
    (h.good.mono fun b hp =>
      ⟨W.U_pos J n hp z,mul_nonneg (gap_pos _).le (extra_pos J n hc P _ _),hC n _ hp z⟩)

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
