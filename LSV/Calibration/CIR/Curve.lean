/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Tangent
import LSV.Calibration.CIR.Perspective

/-!
# Tangent bounds for spatial and directional variations of the partition
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- A fixed-temperature variation of a Gibbs slice. Its forcing has
uniformly bounded derivative in the varying parameter. -/
structure Curve where
  S : ℝ → Slice
  D : ℝ → ℝ → ℝ
  borel : ∀ x, Measurable (D x)
  var : ∀ x, Variation S x
  temp : ∀ x z, (S x).τ = (S z).τ
  deriv : ∀ x, ∀ y > 0, HasDerivAt (fun z => (S z).F y) (D x y) x
  bound : ∃ K : ℝ, 0 < K ∧ ∀ x, ∀ y > 0, |D x y| ≤ K

namespace Curve
variable (C : Curve)

def Ψ (x : ℝ) := (C.S x).psi
def grad (x : ℝ) := ∫ y, (C.S x).u y * C.D x y ∂ray

def increment (x z a : ℝ) :=
  ∫ y, (C.S a).u y * ((C.S z).F y - (C.S x).F y) ∂ray

theorem lip {K : ℝ} (h : ∀ x, ∀ y > 0, |C.D x y| ≤ K) (x z : ℝ) {y : ℝ} (hy : 0 < y) :
    |(C.S z).F y - (C.S x).F y| ≤ K*|z-x| :=
  (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (C.deriv s y hy).hasDerivWithinAt) (fun s _ => h s y hy)
    (mem_univ x) (mem_univ z)

theorem integrable (x z a : ℝ) :
    Integrable (fun y => (C.S a).u y * ((C.S z).F y - (C.S x).F y)) ray := by
  obtain ⟨K,_,h⟩ := C.bound
  refine (C.S a).integrable.mul_bdd (c := K*|z-x|) (((C.S z).measurable.sub
    (C.S x).measurable).aestronglyMeasurable) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => C.lip h x z hy

theorem squeeze (x z : ℝ) :
    C.increment x z x ≤ C.Ψ z-C.Ψ x ∧ C.Ψ z-C.Ψ x ≤ C.increment x z z := by
  have ha := (C.S x).tangent (C.S z) ((C.var z).mode x) (C.temp x z)
    ((C.var z).shape x) (C.integrable x z x)
  have hb := (C.S z).tangent (C.S x) ((C.var x).mode z) (C.temp z x)
    ((C.var x).shape z) (C.integrable z x z)
  have he : C.increment z x z = -C.increment x z z := by
    unfold increment
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    ring
  change C.Ψ x + C.increment x z x ≤ C.Ψ z at ha
  change C.Ψ z + C.increment z x z ≤ C.Ψ x at hb
  constructor <;> linarith

theorem squeeze_div (x z : ℝ) :
    let a := C.increment x z x / (z-x)
    let b := C.increment x z z / (z-x)
    slope C.Ψ x z ∈ Icc (min a b) (max a b) := by
  intro a b
  rw [slope_def_field]
  obtain ⟨ha,hb⟩ := C.squeeze x z
  rcases le_total 0 (z-x) with h|h
  · exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right ha h),
      (div_le_div_of_nonneg_right hb h).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (div_le_div_of_nonpos_of_le h hb),
    (div_le_div_of_nonpos_of_le h ha).trans (le_max_left _ _)⟩

end Curve

end
end LSV.Calibration.CIR
