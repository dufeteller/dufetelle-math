/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceSections

/-!
# The weighted squared increment on every segment between good prices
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


def slopeField (a : ℝ → ℝ) (G : Cylinder → ℝ) (z : ℝ × ℝ) :=
  ∫ y, a y * G (z,y)^2 ∂ray

theorem slopeField_nonneg (ha : ∀ y > 0, 0 ≤ a y) (G : Cylinder → ℝ) (z : ℝ × ℝ) :
    0 ≤ slopeField a G z :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy =>
    mul_nonneg (ha _ hy) (sq_nonneg _))

theorem slopeField_measurable (ha : Measurable a) (hg : Measurable G) :
    Measurable (slopeField a G) :=
  (((ha.comp measurable_snd).mul (hg.pow_const 2)).stronglyMeasurable.integral_prod_right'
    (ν := ray)).measurable

def increment (L : F.Limit) (a : ℝ → ℝ) (t x u y : ℝ) :=
  a y * (L.root .price ((t,x),y)-L.root .price ((t,u),y))^2

theorem validLine.increment_cost (h : L.validLine S G t)
    (hx : x ∈ Icc (-S.K) S.K) (hu : u ∈ Icc (-S.K) S.K)
    (ax : L.AtPrice G (t,x)) (au : L.AtPrice G (t,u))
    (ha : Measurable a) (hn : ∀ y > 0, 0 ≤ a y)
    (hi : Integrable (fun z : ℝ × ℝ => a z.2 * G ((t,z.1),z.2)^2) (S.space.prod ray)) :
    Integrable (L.increment a t x u) ray ∧
    (∫ y, L.increment a t x u y ∂ray) ≤ |x-u| * Strip.line (slopeField a G) t x u := by
  have hj := hi.mono_measure (Measure.prod_mono (show volume.restrict (uIcc x u) ≤ S.space from
    Measure.restrict_mono (uIcc_subset_Icc hx hu) le_rfl) le_rfl)
  let f (z : ℝ × ℝ) := a z.2 * G ((t,z.1),z.2)^2
  have hb : ∀ᵐ y ∂ray, ‖L.increment a t x u y‖ ≤ |x-u| * ∫ v in uIcc x u, f (v,y) := by
    filter_upwards [h.segment hx hu ax au,ae_restrict_mem measurableSet_Ioi] with y he hy
    simp only [increment,Real.norm_of_nonneg (mul_nonneg (hn y hy) (sq_nonneg _)),f,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left he (hn y hy)).trans_eq (mul_left_comm ..)
  have hm (x : ℝ) : Measurable (fun y => L.root .price ((t,x),y)) :=
    (L.root_measurable .price).comp (measurable_const.prodMk measurable_id)
  have hc := hj.integral_prod_right.const_mul |x-u|
  have hk : Integrable (L.increment a t x u) ray :=
    hc.mono' (ha.mul (((hm x).sub (hm u)).pow_const 2)).aestronglyMeasurable hb
  refine ⟨hk,(integral_mono_ae hk hc (hb.mono fun _ hy => (le_norm_self _).trans hy)).trans_eq ?_⟩
  rw [integral_const_mul,← integral_prod_symm _ hj,integral_prod _ hj]
  rfl
end Limit

end Sequence

end
end LSV.Calibration.CIR
