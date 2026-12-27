/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.MomentExtraction

/-!
# Extension from the physical strip to the full spatial plane

Coordinates are reassociated once. The extension is zero off the
physical interval and preserves the L¹ distance on the cylinder.
No statement about weak derivatives is implicit in this extension.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

namespace Model
variable (d : Model)

abbrev ambient := d.clock.prod (volume : Measure (ℝ × ℝ))
def band := (univ : Set ℝ) ×ˢ d.I

theorem band_measurable : MeasurableSet d.band :=
  MeasurableSet.univ.prod d.isOpen.measurableSet

theorem plane_eq : d.plane = (volume : Measure (ℝ × ℝ)).restrict d.band := by
  change _ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (univ ×ˢ d.I)
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  rfl

def extended (p : Cylinder → ℝ) (w : Point) := d.band.indicator (slice p w.1) w.2

theorem extended_nonnegative {p : Cylinder → ℝ} (hp : ∀ z, 0 ≤ p z) (w : Point) :
    0 ≤ d.extended p w := indicator_nonneg (fun _ _ => hp _) _

theorem ambient_eq :
    d.ambient.restrict (univ ×ˢ d.band) = d.clock.prod d.plane := by
  rw [ambient,← Measure.prod_restrict,Measure.restrict_univ,d.plane_eq]

def regroup := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm

theorem regroup_preserving : MeasurePreserving regroup (d.clock.prod d.plane) d.cylinder := by
  unfold cylinder
  rw [d.base_eq]
  exact (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm _

theorem extended_eq (p : Cylinder → ℝ) :
    d.extended p = (univ ×ˢ d.band).indicator (p ∘ regroup) := by
  funext z
  by_cases h : z.2 ∈ d.band <;> simp [extended,h,slice,regroup]
  rfl

theorem extended_measurable {p : Cylinder → ℝ} (hp : Measurable p) :
    Measurable (d.extended p) := by
  rw [d.extended_eq]
  exact (hp.comp regroup.measurable).indicator (MeasurableSet.univ.prod d.band_measurable)

theorem extended_integrable {p : Cylinder → ℝ} (hp : Integrable p d.cylinder) :
    Integrable (d.extended p) d.ambient := by
  rw [d.extended_eq,integrable_indicator_iff (MeasurableSet.univ.prod d.band_measurable),
    IntegrableOn,d.ambient_eq]
  exact d.regroup_preserving.integrable_comp_of_integrable hp

theorem extended_integral (p : Cylinder → ℝ) :
    (∫ w, d.extended p w ∂d.ambient) = ∫ z, p z ∂d.cylinder := by
  rw [d.extended_eq,integral_indicator (MeasurableSet.univ.prod d.band_measurable),d.ambient_eq]
  exact d.regroup_preserving.integral_comp regroup.measurableEmbedding _

theorem extended_distance (p r : Cylinder → ℝ) :
    (∫ w, |d.extended p w - d.extended r w| ∂d.ambient) =
    ∫ z, |p z - r z| ∂d.cylinder := by
  refine Eq.trans ?_ (d.extended_integral (fun z => |p z - r z|))
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases h : z.2 ∈ d.band <;> simp [extended,h,slice]

theorem extended_average (p : Cylinder → ℝ) (t : ℝ) (g : ℝ × ℝ → ℝ) :
    (∫ z, d.extended p (t,z) * g z) = ∫ z, slice p t z * g z ∂d.plane := by
  rw [d.plane_eq,← integral_indicator d.band_measurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z ∈ d.band <;> simp [extended,h]

end Model
end
end LSV.Interval
