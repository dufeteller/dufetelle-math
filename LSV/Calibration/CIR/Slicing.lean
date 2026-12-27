/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LineRepresentative
import LSV.Calibration.FluxEstimates.ScalarSlicing

/-!
# Common full sets for the price and factor representatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Axis
variable (i : Axis)


def sectionAt (u : Cylinder → ℝ) (z : ℝ × ℝ) (x : ℝ) := u (i.sweep (z,x))

variable {i} {r R : ℝ} {u v : Cylinder → ℝ}

theorem cut_integral (i : Axis) (r R : ℝ) (u : Cylinder → ℝ) (z : ℝ × ℝ)
    (f : ℝ → ℝ) (hf : tsupport f ⊆ Ioo (i.left r R) R) :
    (∫ x, i.cut r R u (z,x)*f x) = ∫ x, i.sectionAt u z x*f x := by
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ Icc (i.left r R) R
  · simp only [cut,indicator_of_mem hx,sectionAt]
  have he : f x = 0 := image_eq_zero_of_notMem_tsupport
    fun h => hx (Ioo_subset_Icc_self (hf h))
  simp [he]

theorem Weak.regular (h : i.Weak D P u v) (hr : 0 < r) (ht : r ≤ D.T)
    (hl : r < 1) (hR : 2 < R)
    (hu : IntegrableOn u (D.box r R) (D.model P).cylinder)
    (hv : IntegrableOn v (D.box r R) (D.model P).cylinder) :
    ∀ᵐ b ∂(i.outer D P).restrict (i.panel D r R),
      Line.Regular (i.sectionAt u b) (i.sectionAt v b) (i.left r R) R := by
  let ν := (i.outer D P).restrict (i.panel D r R)
  have cut_int {g : Cylinder → ℝ} (hg : IntegrableOn g (D.box r R) (D.model P).cylinder) :
      ∀ᵐ b ∂ν, Integrable (fun x => i.cut r R g (b,x)) volume := by
    filter_upwards [(i.on_box hr hg).prod_right_ae] with b hb
    exact (integrable_indicator_iff measurableSet_Icc).2 hb
  have he := LSV.FluxEstimates.scalar_test_common_ae_interval ν
    (i.cut r R u) (i.cut r R v) (i.left r R) R (cut_int hu) (cut_int hv)
    (h.fixed_test hr ht (by linarith))
  have ha : i.left r R < 1 := by cases i <;> simp only [left] <;> linarith
  filter_upwards [(i.on_box hr hu).prod_right_ae,(i.on_box hr hv).prod_right_ae,he] with b hf hg hh
  refine Line.regular ha hR hg (weak_interval_representative_increments _ _ _ _
    (by linarith) hf hg ?_)
  intro φ hφ
  have hk := hh φ hφ
  rw [cut_integral _ _ _ _ _ _ hφ,cut_integral _ _ _ _ _ _ (tsupport_deriv_subset.trans hφ)] at hk
  exact hk.symm

end Axis

end
end LSV.Calibration.CIR
