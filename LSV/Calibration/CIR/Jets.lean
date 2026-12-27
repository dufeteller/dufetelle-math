/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LinearGrowth
import LSV.Calibration.CIR.Hessian

/-!
# Continuity of the first and second price jets over all finite-rank parameters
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
variable (φ : ι → smoothCompactTests)

def jet (φ : ι → smoothCompactTests) (z : Inputs ι) (y : ℝ) :=
  ∑ i, z.2.1 i * φ i (z.2.2,y)

theorem jet_measurable (z : Inputs ι) : Measurable (jet φ z) := by
  have hc (i : ι) := (φ i).property.1.continuous
  unfold jet
  fun_prop

theorem jet_continuous (y : ℝ) : Continuous (fun z => jet φ z y) := by
  have hc (i : ι) := (φ i).property.1.continuous
  unfold jet
  fun_prop

include A in
theorem jet_bound (w : Inputs ι) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 w, ∀ y, |jet φ z y| ≤ B := by
  let R : Stage ι := ⟨A.P,A.U,φ⟩
  have hc : Continuous (fun z : Inputs ι => R.cap z.2.1) :=
    R.cap_continuous.comp continuous_snd.fst
  refine ⟨|R.cap w.2.1|+1,by positivity,?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show R.cap w.2.1 < |R.cap w.2.1|+1 by linarith [le_abs_self (R.cap w.2.1)]))]
    with z hz y
  exact (R.bound z.2.1 z.2.2 y).trans hz.le

theorem jet_control : A.Controlled (jet φ) := by
  refine ⟨jet_measurable φ,fun y _ => jet_continuous φ y,fun w => ?_⟩
  obtain ⟨B,hB,h⟩ := A.jet_bound φ w
  refine ⟨0,B,hB,?_⟩
  filter_upwards [h] with z hz y hy
  rw [pow_zero,div_one]
  exact (hz _).trans (le_mul_of_one_le_right hB.le (by linarith))

def slopeX (w : Inputs ι) := (A.horizontal w.1 w.2.1).grad w.2.2

theorem dx_eq (w : Inputs ι) (y : ℝ) :
    A.dx w.2.1 (w.2.2,y) = jet (testDx ∘ A.test) w y := by
  rw [dx,V5.spatial_dx,V5.spatial_apply,div_one]
  rfl

theorem dxx_eq (w : Inputs ι) (y : ℝ) :
    testDx (A.dx w.2.1) (w.2.2,y) = jet (testDx ∘ testDx ∘ A.test) w y := by
  have he : A.dx w.2.1 = V5.spatial (testDx ∘ A.test) w.2.1 1 := by
    apply Subtype.ext
    funext p
    exact V5.spatial_dx A.test w.2.1 1 p
  rw [he,V5.spatial_dx,V5.spatial_apply,div_one]
  rfl

theorem slopeX_eq (w : Inputs ι) :
    A.slopeX w = ∫ y, (A.slice w).u y * jet (testDx ∘ A.test) w y ∂ray := by
  change (∫ y, (A.slice w).u y * A.dx w.2.1 (w.2.2,y) ∂ray) = _
  simp_rw [A.dx_eq]

theorem continuous_slopeX : Continuous A.slopeX := by
  rw [funext A.slopeX_eq]
  exact (A.jet_control _).average

end Stage

end
end LSV.Calibration.CIR
