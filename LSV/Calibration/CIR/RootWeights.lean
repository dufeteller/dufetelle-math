/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.VerticalRoot
import LSV.Calibration.CIR.MeanLimit

/-!
# The two interior roots and the weights for their derivatives in (1.2)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)

inductive Axis where
  | price
  | factor

namespace Axis
variable (i : Axis)

def law (p : Cylinder → ℝ) : Cylinder → ℝ :=
  match i with
  | .price => Physical.tilted p
  | .factor => p

def mass (P : Parameters) (y : ℝ) : ℝ :=
  match i with
  | .price => 1
  | .factor => y^(P.ν-1)

def cost (P : Parameters) (m : Mode) (y : ℝ) : ℝ :=
  match i with
  | .price => m.w y
  | .factor => m.w y*y^P.ν

def base (P : Parameters) (q : ℝ × ℝ → ℝ) (z : Cylinder) := q z.1 * i.mass P z.2

def weight (P : Parameters) (q : ℝ × ℝ → ℝ) (a : ℕ) (m : Mode) (z : Cylinder) :=
  z.1.1^a * q z.1 * (4*i.cost P m z.2)

def root (P : Parameters) (q : ℝ × ℝ → ℝ) (p : Cylinder → ℝ) (z : Cylinder) :=
  √(i.law p z / i.base P q z)

theorem mass_pos (P : Parameters) {y : ℝ} (hy : 0 < y) : 0 < i.mass P y := by
  cases i
  · exact one_pos
  exact rpow_pos_of_pos hy _

theorem cost_pos (P : Parameters) (m : Mode) {y : ℝ} (hy : 0 < y) : 0 < i.cost P m y := by
  cases i
  · exact (m.bounds hy).1
  exact mul_pos (m.bounds hy).1 (rpow_pos_of_pos hy _)

theorem base_measurable (P : Parameters) {q : ℝ × ℝ → ℝ} (hq : Measurable q) :
    Measurable (i.base P q) := by
  have hm : Measurable (i.mass P) := by
    cases i
    · exact measurable_const
    exact measurable_id.pow_const _
  exact (hq.comp measurable_fst).mul (hm.comp measurable_snd)

theorem weight_measurable (P : Parameters) {q : ℝ × ℝ → ℝ} (hq : Measurable q)
    (a : ℕ) (m : Mode) : Measurable (i.weight P q a m) := by
  have hm : Measurable (i.cost P m) := by
    cases i
    · exact m.measurable
    exact m.measurable.mul (measurable_id.pow_const _)
  exact (((measurable_fst.comp measurable_fst).pow_const a).mul
    (hq.comp measurable_fst)).mul (measurable_const.mul (hm.comp measurable_snd))

end Axis

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (w : Inputs ι) (B : Barrier A.P A.U)

def gradient (i : Axis) (y : ℝ) :=
  match i with
  | .price => A.rootSlope w.1 w.2.1 (w.2.2,y)
  | .factor => A.verticalGradient w B y

theorem gradient_measurable (hp : B.Polynomial) (i : Axis) :
    Measurable (fun z : Inputs ι × ℝ => A.gradient z.1 B i z.2) := by
  cases i
  · have hm := A.M_continuous.measurable.comp
      (show Measurable (Prod.fst : Inputs ι × ℝ → _) from measurable_fst)
    exact ((((measurable_snd.mul A.u_measurable).div hm).sqrt).mul
      A.xScore_measurable).div_const 2
  exact A.verticalGradient_measurable B hp

theorem gradient_integral_le (hp : B.Polynomial) (i : Axis) :
    let g (y : ℝ) := 4*i.cost A.P A.U.mode y*(A.gradient w B i y)^2
    Integrable g ray ∧ (∫ y, g y ∂ray) ≤ A.plainFisher B w := by
  cases i
  · obtain ⟨hi,he⟩ := A.gradient_integral w.1 w.2.1 w.2.2
    exact ⟨hi,he.trans_le (le_add_of_nonneg_right (A.I_nonneg w B))⟩
  obtain ⟨hi,he⟩ := A.verticalEnergy_integral w B hp
  exact ⟨hi,he.trans_le (le_add_of_nonneg_left (A.X_nonneg w))⟩

end Stage

end
end LSV.Calibration.CIR
