/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootWeights

/-!
# Scaled gradients on the cylinder, including both dissipation regimes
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


def gradient (n : ℕ) (i : Axis) (z : Cylinder) :=
  (F.A n).gradient (F.input n (D.date z.1.1) z.1.2) F.B i z.2

def scaled (n : ℕ) (i : Axis) (z : Cylinder) :=
  √(i.weight P F.q.q F.m F.U.mode z) * F.gradient n i z

theorem gradient_measurable (n : ℕ) (i : Axis) : Measurable (F.gradient n i) :=
  ((F.A n).gradient_measurable F.B F.polynomial i).comp
    (((F.input_continuous n).measurable.comp
      ((D.date_measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)

theorem scaled_measurable (n : ℕ) (i : Axis) : Measurable (F.scaled n i) :=
  (i.weight_measurable P F.q.measurable F.m F.U.mode).sqrt.mul (F.gradient_measurable n i)

theorem gradient_eq (n : ℕ) (i : Axis) (t : D.Time) (x y : ℝ) :
    F.gradient n i ((t,x),y) = (F.A n).gradient (F.input n t x) F.B i y := by
  simp only [gradient,Market.date,dite_eq_left t.2]

theorem base_pos (i : Axis) (t : D.Time) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < i.base P F.q.q ((t,x),y) :=
  mul_pos (F.q.positive _ t.2 _) (i.mass_pos _ hy)

theorem weight_pos (i : Axis) (t : D.Time) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < i.weight P F.q.q F.m F.U.mode ((t,x),y) :=
  mul_pos (mul_pos (pow_pos t.2.1 _) (F.q.positive _ t.2 _))
    (mul_pos (by norm_num) (i.cost_pos _ _ hy))

theorem ae_interior (D : Market) (P : Parameters) :
    ∀ᵐ z ∂(D.model P).cylinder, z.1.1 ∈ Ioc 0 D.T ∧ 0 < z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (Limit.dates D P)).and
    ((D.model P).ae_domain.mono fun _ hz => hz.2)

theorem gradient_section (n : ℕ) (i : Axis) (t : D.Time) (x : ℝ) :
    Integrable (fun y => F.scaled n i ((t,x),y)^2) ray ∧
    (∫ y, F.scaled n i ((t,x),y)^2 ∂ray) ≤ F.q.q (t,x)*F.sectionCost n t x := by
  let w := F.input n t x
  let g (y : ℝ) := 4*i.cost P F.U.mode y*((F.A n).gradient w F.B i y)^2
  have he : (fun y => F.scaled n i ((t,x),y)^2) =ᵐ[ray]
      fun y => F.q.q (t,x)*(t.val^F.m*g y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [scaled,mul_pow,sq_sqrt (F.weight_pos i t x hy).le,F.gradient_eq]
    dsimp only [g,w,Axis.weight]
    ring
  obtain ⟨hi,hb⟩ := (F.A n).gradient_integral_le w F.B F.polynomial i
  have hh : Integrable g ray := hi
  refine ⟨((hh.const_mul _).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb
    (pow_nonneg t.2.1.le F.m)).trans (F.controls_Fisher n t x)) (F.q.positive _ t.2 x).le

end Sequence

end
end LSV.Calibration.CIR
