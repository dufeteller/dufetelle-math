/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootFields

/-!
# Both scaled gradients are uniformly square integrable on the full horizon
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


theorem gradient_slice (n : ℕ) (i : Axis) (t : D.Time) :
    let G := fun z => F.scaled n i z^2
    Integrable (Model.slice G t) (D.model P).plane ∧
    (D.model P).spatialMass G t ≤ F.spend n t := by
  intro G
  let g := Model.slice G t
  have hm : Measurable g := Model.slice_measurable ((F.scaled_measurable n i).pow_const 2) _
  obtain ⟨hi,he⟩ := Score.density_integral F.q t.2 (F.sectionCost_integrable n t)
  have hp (x y : ℝ) : 0 ≤ g (x,y) := sq_nonneg _
  have hb (x : ℝ) : (∫ y, g (x,y) ∂ray) ≤ F.q.q (t,x)*F.sectionCost n t x :=
    (F.gradient_section n i t x).2
  have hj : Integrable g (D.model P).plane := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (F.gradient_section n i t x).1,?_⟩
    refine hi.mono' (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (hp x _),Real.norm_of_nonneg (integral_nonneg (hp x))]
    exact hb x
  refine ⟨hj,?_⟩
  rw [Model.spatialMass,integral_prod _ hj,F.spend_eq,← he]
  exact integral_mono hj.integral_prod_left hi hb

theorem gradient_spending (n : ℕ) (i : Axis) :
    MemLp (F.scaled n i) 2 (D.model P).cylinder ∧
    (∫ z, F.scaled n i z^2 ∂(D.model P).cylinder) ≤ ∫ t in Ioc 0 D.T, F.spend n t := by
  have he : (D.model P).clock = volume.restrict (Ioc 0 D.T) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hi : Integrable (F.spend n) (D.model P).clock := by
    rw [he]
    exact (F.valid n).2.2.2.1
  obtain ⟨hj,hb⟩ := Model.spatial_mass_bound ((F.scaled_measurable n i).pow_const 2)
    (fun z => sq_nonneg _) hi ((D.model P).ae_clock.mono fun t ht => F.gradient_slice n i ⟨t,ht⟩)
  refine ⟨(memLp_two_iff_integrable_sq (F.scaled_measurable n i).aestronglyMeasurable).mpr hj,
    hb.trans ?_⟩
  rw [he]

theorem gradient_budget (n : ℕ) (i : Axis) :
    MemLp (F.scaled n i) 2 (D.model P).cylinder ∧
    (∫ z, F.scaled n i z^2 ∂(D.model P).cylinder) ≤ F.K := by
  obtain ⟨hi,hb⟩ := F.gradient_spending n i
  exact ⟨hi,hb.trans (F.split_bound n D.terminal).2.2⟩

end Sequence

end
end LSV.Calibration.CIR
