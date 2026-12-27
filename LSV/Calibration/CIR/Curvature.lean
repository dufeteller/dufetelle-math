/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Jets
import LSV.Calibration.CIR.ActualCenter

/-!
# Continuous spatial curvature and the full fixed-dual differentiability statements
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open LSV.Interval (testDx)

def square (z : Inputs ι) (y : ℝ) :=
  (jet (testDx ∘ A.test) z y-A.slopeX z)^2/(A.slice z).scale y

theorem square_control : A.Controlled A.square := by
  refine ⟨fun z => ?_,fun y hy => ?_,fun w => ?_⟩
  · exact (((jet_measurable _ z).sub measurable_const).pow_const (2:ℕ)).div
      (measurable_const.mul (A.slice z).mode.measurable)
  · have hs : Continuous (fun z : Inputs ι => (A.slice z).scale y) :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_const (y := A.U.mode.w y))
    exact (((jet_continuous _ _).sub A.continuous_slopeX).pow 2).div hs
      (fun z => ((A.slice z).scale_pos hy).ne')
  obtain ⟨B,hB,h⟩ := A.jet_bound (testDx ∘ A.test) w
  let L := |A.slopeX w|+1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨1,(B+L)^2,by positivity,?_⟩
  filter_upwards [h,A.continuous_slopeX.abs.continuousAt.eventually
    (gt_mem_nhds (show |A.slopeX w| < L from lt_add_one _))] with z hz hs y hy
  rw [square,abs_div,abs_of_pos ((A.slice z).scale_pos hy),abs_of_nonneg (sq_nonneg _),
    pow_one,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ ((A.slice z).scale_pos hy).le
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (hz y) (le_of_lt hs))) _).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith))

def slopeXX (w : Inputs ι) := (∫ y, (A.slice w).u y * jet (testDx ∘ testDx ∘ A.test) w y ∂ray) +
    ∫ y, (A.slice w).u y * A.square w y ∂ray

theorem continuous_slopeXX : Continuous A.slopeXX :=
  (A.jet_control _).average.add A.square_control.average

theorem slopeX_diff (t : Ioi (0:ℝ)) (v : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun z => A.slopeX (t,v,z)) (A.slopeXX (t,v,x)) x := by
  let w : Inputs ι := (t,v,x)
  let C := A.horizontal t v
  have he : A.slopeXX w = ∫ y, C.curvature (A.spatialTest v) x y ∂ray := by
    rw [slopeXX,← integral_add ((A.jet_control _).integrable w) (A.square_control.integrable w)]
    apply integral_congr_ae
    filter_upwards with y
    change _ = (A.slice w).u y * (testDx (A.dx w.2.1) (w.2.2,y) +
      (A.dx w.2.1 (w.2.2,y)-A.slopeX w)^2/(A.slice w).scale y)
    rw [A.dxx_eq,A.dx_eq,square,mul_add]
  rw [he]
  exact A.psi_dxx t v x

theorem regularity :
    Continuous A.entropy ∧ Continuous A.slopeX ∧ Continuous A.slopeXX ∧
    ∀ (t : Ioi (0:ℝ)) (v : ι → ℝ) (x : ℝ),
      HasDerivAt (fun z => (A.slice (t,v,z)).psi) (A.slopeX (t,v,x)) x ∧
      HasDerivAt (fun z => A.slopeX (t,v,z)) (A.slopeXX (t,v,x)) x ∧
      ∀ (τ : ℝ → Ioi (0:ℝ)) (r c : ℝ), τ r = t →
        HasDerivAt (fun z => (τ z).val) c r →
        HasDerivAt (fun z => (A.slice (τ z,v,x)).psi) (-c*A.entropy (t,v,x)) r := by
  refine ⟨A.continuous_entropy,A.continuous_slopeX,A.continuous_slopeXX,fun t v x =>
    ⟨A.psi_dx t v x,A.slopeX_diff t v x,?_⟩⟩
  rintro τ r c rfl ht
  exact A.thermal_diff v x τ ht

end Stage

end
end LSV.Calibration.CIR
