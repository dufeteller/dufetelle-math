/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LimitCurve

/-!
# Uniform superlinear confinement on the physical cylinder, including the selected limit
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


def totalBudget := ∫ _ : ℝ, F.budget ∂(D.model P).clock

def weight (z : Cylinder) := |F.U.U z.2|

theorem weight_measurable : Measurable F.weight :=
  (F.U.measurable.comp measurable_snd).norm

theorem weight_bound (n : ℕ) :
    Integrable (fun z => F.weight z*F.density n z) (D.model P).cylinder ∧
    (∫ z, F.weight z*F.density n z ∂(D.model P).cylinder) ≤ F.totalBudget := by
  refine Model.spatial_mass_bound (d := D.model P) (F.weight_measurable.mul (F.measurable n))
    (fun z => mul_nonneg (abs_nonneg _) (F.nonnegative n z)) (integrable_const F.budget) ?_
  filter_upwards [(D.model P).ae_clock] with t ht
  obtain ⟨hl,_,_,_,hi,hh⟩ := F.controlled n t
  have he : (fun z : ℝ × ℝ => F.U.U z.2) =ᵐ[(F.law n t : Measure (ℝ × ℝ))]
      fun z => |F.U.U z.2| := hl.mono fun z hz =>
    (abs_of_nonneg ((add_nonneg zero_le_one hz).trans (F.U.growth z.2 hz))).symm
  have hj := hi.congr he
  rw [integral_congr_ae he] at hh
  have hm := Model.slice_measurable (F.measurable n) t
  have hp (z) : 0 ≤ Model.slice (F.density n) t z := F.nonnegative n _
  rw [F.slice_law n ht,Model.sliceLaw,integrable_withDensity_iff_integrable_smul₀'
    hm.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hj
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] at hj
  rw [F.slice_law n ht,Model.sliceLaw,integral_withDensity_ofReal _ _ hm.aemeasurable
    (ae_of_all _ hp)] at hh
  have hf : Model.slice (fun z => F.weight z*F.density n z) t =
      fun z => Model.slice (F.density n) t z * |F.U.U z.2| := by
    funext z
    exact mul_comm _ _
  rw [Model.spatialMass,hf]
  exact ⟨hj,hh⟩

namespace Limit
variable {F} (L : F.Limit)

theorem weight_budget :
    Integrable (fun z => F.weight z * L.p z) (D.model P).cylinder ∧
      (∫ z, F.weight z * L.p z ∂(D.model P).cylinder) ≤ F.totalBudget := by
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ L.density.2.1
    L.density.1 L.density.2.2
  exact LSV.nonnegative_fatou_bound (fun n z => F.weight z * F.density (L.σ (ns n)) z)
    _ _ (fun n => (F.weight_bound _).1) (F.weight_measurable.mul L.measurable).aestronglyMeasurable
    (fun n => ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (F.nonnegative _ z))
    (ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (L.nonnegative z))
    (fun n => (F.weight_bound _).2) (hae.mono fun z hz => hz.const_mul (F.weight z))

end Limit
end Sequence

end
end LSV.Calibration.CIR
