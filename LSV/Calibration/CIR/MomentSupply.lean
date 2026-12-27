/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentCut
import LSV.Calibration.CIR.FactorTransfer
import LSV.Calibration.CIR.DynamicGradient

/-!
# Positive conditional moments with a uniform integral, before taking powers of the mean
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

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0} (n : ℕ)


def supplied (b : ℝ) (z : ℝ × ℝ) := SmoothCut.C P.ν +
  ∫ y, y^b*U.h.conditional (z,y) ∂ray

theorem supplied_meas (b : ℝ) : Measurable (U.supplied b) :=
  measurable_const.add (((measurable_snd.pow_const b).mul
    U.h.conditional_measurable).stronglyMeasurable.integral_prod_right'.measurable)

structure Supply (b H : ℝ) : Prop where
  bound : Budget U.law (U.supplied b) H
  rows : ∀ᵐ z ∂U.law, Integrable (fun y => y^b*U.h.conditional (z,y)) ray

theorem supply_of_cylinder
    (hi : Budget (D.model P).cylinder (fun z => z.2^b*U.h.p z) K) :
    U.Supply b (SmoothCut.C P.ν*mass D.T m+D.T^m*K) := by
  let f (z : ℝ × ℝ) := ∫ y, y^b*U.h.conditional (z,y) ∂ray
  have hf : Measurable f := ((measurable_snd.pow_const b).mul
    U.h.conditional_measurable).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨hj,hb⟩ := (hi.scale (pow_nonneg D.pos.le m)).dominate
    ((measurable_fst.fst.pow_const m).mul
      ((measurable_snd.pow_const b).mul U.h.measurable)).aestronglyMeasurable (by
        filter_upwards [(D.model P).ae_domain] with z hz
        have ht : z.1.1 ∈ Icc 0 D.T := hz.1
        have hu : 0 ≤ z.2 := hz.2.le
        have hh := mul_nonneg (rpow_nonneg hu b) (U.h.nonnegative z)
        simp only [Pi.mul_apply]
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.1 _) hh)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) hh)
  have he := U.conditional_power (p := 1) le_rfl (f := fun y => y^b)
    (measurable_id.pow_const b) (fun _ hy => rpow_nonneg hy.le _) hf (fun _ _ => rfl)
    (K := D.T^m*K) (by simp only [rpow_one]; exact ⟨hj,(le_abs_self _).trans hb⟩)
  simp only [rpow_one] at he
  have hh := (U.one_budget.scale (SmoothCut.pos P.ν).le).add he.2
  simp only [mul_one] at hh
  exact ⟨hh,he.1⟩

theorem uniform_supply (P : Parameters) (D : Market) (m : ℕ) (hr : D.Spatial k) (hb : 1 < b)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T)
      {reg : Regime} (V : Construction (D.withTarget A) P μ m reg),
      V.Supply b B := by
  obtain ⟨K,hK⟩ := uniform_cylinder P D m hr hb hx hy hi
  exact ⟨SmoothCut.C P.ν*mass D.T m+D.T^m*K,fun {_} A {_} V =>
    V.supply_of_cylinder (hK A V)⟩

theorem two_bounds (hb : 1 < b) (h : U.Supply b H) :
    ∀ᵐ z ∂U.law, 1 ≤ U.supplied b z ∧ ∀ j,
      (U.layer j z)⁻¹ ≤ Truncated.cost P.ν*(1+radius j*U.I z) ∧
      U.M z ≤ 3*radius j*U.layer j z+4*(U.supplied b z)^(1/b)*(U.layer j z)^(1-1/b) := by
  filter_upwards [h.rows,U.F.paid_ac.ae_le (U.F.prices_ac.ae_le U.profiles)] with z hi hz
  obtain ⟨Q,hq,hm,he⟩ := hz
  have hu : (fun y => y^b*U.h.conditional (z,y)) =ᵐ[ray] fun y => y^b*Q.u y :=
    hq.mono fun _ hy => congrArg (_ * ·) hy.symm
  have hv : Truncated.Z Q b = U.supplied b z := by
    rw [Truncated.Z,supplied,integral_congr_ae hu]
  rw [← hv,← he,← hm]
  refine ⟨(SmoothCut.one_le _).trans (Truncated.Z_lower Q _),fun j => ?_⟩
  have hl : U.layer j z = SmoothCut.L Q j := integral_congr_ae
    (hq.mono fun _ hy => congrArg (_ * ·) hy.symm)
  rw [hl]
  exact Truncated.estimate_fifty_seven Q j hb (hi.congr hu)
end Quadratic.Construction
end
end LSV.Calibration.CIR
