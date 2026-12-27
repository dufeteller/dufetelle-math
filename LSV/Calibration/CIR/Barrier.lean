/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RadialCost
import LSV.Calibration.CIR.Cost

/-!
# Integrating the generator of a singular Lyapunov potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

structure Barrier (P : Parameters) (U : Potential) where
  slope : ℝ → ℝ
  curvature : ℝ → ℝ
  first : ∀ y > 0, HasDerivAt U.U (slope y) y
  second : ∀ y > 0, HasDerivAt slope (curvature y) y
  measurable : Measurable (fun y => P.generator y (slope y) (curvature y))
  growth : ∃ α b C : ℝ, α < P.ν ∧ 0 < b ∧ ∀ y > 0,
    |P.generator y (slope y) (curvature y)| ≤ C * (1 + Weighted.R α b y)

namespace Barrier
variable {P : Parameters} {U : Potential} (B : Barrier P U)

def drift (y : ℝ) := P.generator y (B.slope y) (B.curvature y)

theorem measured : Measurable B.drift := B.measurable

end Barrier

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (B : Barrier A.P A.U)

def vertical (w : Inputs ι) := ∫ y, (A.slice w).u y * B.drift y ∂ray

theorem vertical_measurable : Measurable (A.vertical B) := by
  have hm := A.u_measurable.mul (B.measured.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable

theorem vertical_bound :
    ∃ α b C : ℝ, α < A.P.ν ∧ 0 < b ∧ ∀ w : Inputs ι,
      Integrable (fun y => (A.slice w).u y * B.drift y) ray ∧
        ‖A.vertical B w‖ ≤ C * (A.slice w).total α b := by
  obtain ⟨α,b,C,hα,hb,h⟩ := B.growth
  refine ⟨α,b,C,hα,hb,fun w => ?_⟩
  let S := A.slice w
  have hi := (S.radial hα hb).1.const_mul C
  have he : ∀ᵐ y ∂ray, ‖S.u y * B.drift y‖ ≤ C * S.budget α b y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul,Real.norm_of_nonneg (S.u_pos hy).le,Real.norm_eq_abs,Slice.budget,
      ← mul_assoc,mul_comm (S.u y)]
    exact mul_le_mul_of_nonneg_right (h y hy) (S.u_pos hy).le
  have hj := hi.mono' (S.measurable_u.mul B.measured).aestronglyMeasurable he
  refine ⟨hj,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [Slice.total,← integral_const_mul]
  exact integral_mono_ae hj.norm hi he

theorem drift_integrable (w : Inputs ι) :
    Integrable (fun y => (A.slice w).u y * B.drift y) ray := by
  obtain ⟨_,_,_,_,_,h⟩ := A.vertical_bound B
  exact (h w).1

theorem vertical_integrable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ) :
    Integrable (fun x => A.vertical B (t,v,x)) (Q : Measure ℝ) := by
  obtain ⟨α,b,C,hα,hb,h⟩ := A.vertical_bound B
  exact ((A.radial_integrable hα hb Q t v).const_mul C).mono'
    ((A.vertical_measurable B).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun x => (h (t,v,x)).2)

end Stage

end
end LSV.Calibration.CIR
