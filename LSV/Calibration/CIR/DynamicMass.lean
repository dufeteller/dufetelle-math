/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicLines

/-!
# Price gradients of bounded moments of the size-biased law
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


structure Multiplier where
  w : ℝ → ℝ
  B : ℝ
  meas : Measurable w
  pos : 0 < B
  bound : ∀ y > 0, w y ∈ Icc 0 B

variable (b : Multiplier)

def density (s : Cylinder) := b.w s.2 * U.root s^2
def differential (s : Cylinder) := b.w s.2 * (2*U.root s*U.slope s)
def S (z : ℝ × ℝ) := ∫ y, U.density b (z,y) ∂ray
def dS (z : ℝ × ℝ) := ∫ y, U.differential b (z,y) ∂ray

theorem density_meas : Measurable (U.density b) :=
  (b.meas.comp measurable_snd).mul ((U.h.root_measurable .price).pow_const 2)

theorem differential_meas : Measurable (U.differential b) :=
  (b.meas.comp measurable_snd).mul ((measurable_const.mul
    (U.h.root_measurable .price)).mul (U.energy.weak .price).measurable)

theorem S_meas : Measurable (U.S b) :=
  (U.density_meas b).stronglyMeasurable.integral_prod_right'.measurable

theorem dS_meas : Measurable (U.dS b) :=
  (U.differential_meas b).stronglyMeasurable.integral_prod_right'.measurable

theorem density_row (hz : U.h.Fibre z) :
    Integrable (fun y => U.density b (z,y)) ray ∧
    (∫ y, ‖U.density b (z,y)‖ ∂ray) ≤ b.B := by
  have hh : ∀ᵐ y ∂ray, ‖U.density b (z,y)‖ ≤ b.B * U.root (z,y)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨hl,hu⟩ := b.bound y hy
    rw [density,Real.norm_of_nonneg (mul_nonneg hl (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have hi := hz.biased.1.const_mul b.B
  have hj := hi.mono' ((U.density_meas b).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable hh
  refine ⟨hj,(integral_mono_ae hj.norm hi hh).trans_eq ?_⟩
  rw [integral_const_mul,hz.biased.2,mul_one]

theorem differential_point {y : ℝ} (hy : 0 < y) :
    0 ≤ U.density b (z,y) ∧ 0 ≤ b.B * U.charge (z,y) ∧
    U.differential b (z,y)^2 ≤ U.density b (z,y) * (b.B * U.charge (z,y)) := by
  obtain ⟨hl,hu⟩ := b.bound y hy
  rw [U.charge_eq,density,differential]
  have hp := b.pos
  refine ⟨mul_nonneg hl (sq_nonneg _),by positivity,?_⟩
  calc
    _ = b.w y * U.root (z,y)^2 * (b.w y * (4*U.slope (z,y)^2)) := by ring
    _ ≤ _ := by dsimp; gcongr

theorem differential_row (hz : U.h.Fibre z)
    (hi : Integrable (fun y => U.charge (z,y)) ray) :
    Integrable (fun y => U.differential b (z,y)) ray ∧
    U.dS b z ^ 2 ≤ U.S b z * (b.B*U.X z) ∧
    (∫ y, ‖U.differential b (z,y)‖ ∂ray) ≤ b.B * (1+U.X z) := by
  have hs := U.density_row b hz
  have hv := hi.const_mul b.B
  have hh : ∀ᵐ y ∂ray, 0 ≤ U.density b (z,y) ∧ 0 ≤ b.B * U.charge (z,y) ∧
      U.differential b (z,y)^2 ≤ U.density b (z,y) * (b.B * U.charge (z,y)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => U.differential_point b hy
  obtain ⟨hj,hb⟩ := integral_product_bound hs.1 hv
    ((U.differential_meas b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hh
  rw [integral_const_mul] at hb
  refine ⟨hj,hb,(integral_mono_ae hj.norm (hs.1.norm.fun_add hv) ?_).trans ?_⟩
  · filter_upwards [hh] with y hy
    change ‖U.differential b (z,y)‖ ≤ ‖U.density b (z,y)‖ + b.B * U.charge (z,y)
    rw [Real.norm_of_nonneg hy.1,Real.norm_eq_abs]
    nlinarith only [hy.1,hy.2.1,hy.2.2,sq_abs (U.differential b (z,y)),
      sq_nonneg (U.density b (z,y) - b.B * U.charge (z,y))]
  rw [integral_add hs.1.norm hv,integral_const_mul,mul_add,mul_one]
  exact add_le_add_left hs.2 _

end Quadratic.Construction
end
end LSV.Calibration.CIR
