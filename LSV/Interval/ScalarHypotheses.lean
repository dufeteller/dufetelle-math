/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.TargetSections
import LSV.ScalarWeakBridge

/-!
# Scalar coefficient assumptions

Bridge from section representatives in (H) to the weak test formulation
used by the scalar existence and parametrix theorems.
-/

open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Interval

theorem sectionDerivative_iff_weak (f D : ℝ → ℝ) :
    SectionDerivative univ f D ↔ HasWeakScalarDerivative f D := by
  rw [sectionDerivative_univ_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,fun φ => h.2.2 _ φ.property.1 φ.property.2⟩,
    fun h => ⟨h.1,h.2.1,fun φ hs hc => h.2.2 ⟨φ,hs,hc⟩⟩⟩

variable {d : Model}

theorem Target.weak (H : Target d) :
    ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => H.ax (t,x)) ∧
      HasWeakScalarDerivative (fun x => H.ax (t,x)) (fun x => H.axx (t,x)) :=
  H.sections.mono fun _ ht => ⟨(sectionDerivative_iff_weak _ _).mp ht.2.1,
    (sectionDerivative_iff_weak _ _).mp ht.2.2.1⟩

theorem Target.continuous (H : Target d) :
    ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)) :=
  H.sections.mono fun _ ht => ht.1

theorem Target.ordered (H : Target d) : H.amin ≤ H.amax :=
  let h := H.bounds 0 ⟨le_rfl,d.T_pos.le⟩ 0
  h.1.trans h.2

theorem Target.abs_le (H : Target d) (t : ℝ) (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    |d.a (t,x)| ≤ H.amax := by
  have h := H.bounds _ ht x
  rw [abs_of_pos (H.amin_pos.trans_le h.1)]
  exact h.2

end LSV.Interval
