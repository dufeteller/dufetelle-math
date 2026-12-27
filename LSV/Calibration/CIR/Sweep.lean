/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakEnergy
import LSV.WeakTorusEntropyFibres

/-!
# Putting either physical derivative in the last coordinate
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


def sweep : Cylinder ≃ᵐ Cylinder := match i with
  | .price => (MeasurableEquiv.prodAssoc).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  | .factor => MeasurableEquiv.refl _

@[simp] theorem twice (z : Cylinder) : i.sweep (i.sweep z) = z := by cases i <;> rfl

def outer (D : Market) (P : Parameters) : Measure (ℝ × ℝ) :=
  match i with
  | .price => (D.model P).clock.prod ray
  | .factor => (D.model P).base

def inner : Measure ℝ := match i with
  | .price => volume
  | .factor => ray

instance outer_sigma : SigmaFinite (i.outer D P) := by
  cases i <;> simp only [outer] <;> infer_instance
instance inner_sigma : SigmaFinite i.inner := by
  cases i <;> simp only [inner] <;> infer_instance

theorem preserve (D : Market) (P : Parameters) :
    MeasurePreserving i.sweep ((i.outer D P).prod i.inner) (D.model P).cylinder := by
  cases i
  · rw [Model.cylinder,Model.base_eq]
    exact (measurePreserving_prodAssoc (D.model P).clock volume ray).symm.comp
      (((MeasurePreserving.id (D.model P).clock).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc (D.model P).clock ray volume))
  exact MeasurePreserving.id _

def left (r R : ℝ) := match i with
  | .price => -R
  | .factor => r

def panel (D : Market) (r R : ℝ) : Set (ℝ × ℝ) := match i with
  | .price => Icc r D.T ×ˢ Icc r R
  | .factor => Icc r D.T ×ˢ Icc (-R) R

theorem panel_measurable (D : Market) (r R : ℝ) : MeasurableSet (i.panel D r R) := by
  cases i <;> exact measurableSet_Icc.prod measurableSet_Icc

theorem box_eq {r R : ℝ} (z : Cylinder) :
    i.sweep z ∈ D.box r R ↔ z ∈ i.panel D r R ×ˢ Icc (i.left r R) R := by
  cases i
  · change ((_ ∧ _) ∧ _) ↔ (_ ∧ _) ∧ _
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rfl

theorem inner_eq {r R : ℝ} (hr : 0 < r) :
    i.inner.restrict (Icc (i.left r R) R) = volume.restrict (Icc (i.left r R) R) := by
  cases i
  · rfl
  exact Measure.restrict_restrict_of_subset fun _ hx => hr.trans_le hx.1

theorem on_box {r R : ℝ} (hr : 0 < r) {u : Cylinder → ℝ}
    (hu : IntegrableOn u (D.box r R) (D.model P).cylinder) :
    Integrable (u ∘ i.sweep)
      (((i.outer D P).restrict (i.panel D r R)).prod (volume.restrict (Icc (i.left r R) R))) := by
  rw [← i.inner_eq hr,Measure.prod_restrict]
  have he : i.panel D r R ×ˢ Icc (i.left r R) R = i.sweep ⁻¹' D.box r R :=
    Set.ext fun z => (i.box_eq z).symm
  rw [he]
  exact ((i.preserve D P).restrict_preimage (D.box_compact _ _).measurableSet).integrable_comp_of_integrable hu

end Axis

end
end LSV.Calibration.CIR
