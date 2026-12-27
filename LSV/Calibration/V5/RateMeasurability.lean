/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.EnergyRate

/-!
# Joint measurability of the conditional dissipation and entropy
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


theorem measurable_trial (φ : ι → smoothCompactTests) :
    Measurable (fun w : Inputs d ι × ℝ => trialSum φ w.1 w.2) := by
  have hc (i : ι) := (φ i).property.1.continuous
  unfold trialSum
  fun_prop

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)

theorem density_measurable :
    Measurable (fun w : Inputs d ι × ℝ => A.density w.1 w.2) := by
  let e (w : Inputs d ι × ℝ) := exp ((A.atTime w.1.1).exponent w.1.2.1 w.1.2.2 w.2)
  have he : Measurable e := by
    have hu := P.mU
    have ht (i : ι) := (A.test i).continuous
    simp only [e,exponent,atTime]
    fun_prop
  have hp : Measurable (fun z : Inputs d ι => (A.atTime z.1).partition z.2.1 z.2.2) :=
    (he.stronglyMeasurable.integral_prod_right' (ν := volume.restrict d.I)).measurable
  exact he.div (hp.comp measurable_fst)

theorem law_measurable {f : Inputs d ι → ℝ → ℝ}
    (hf : Measurable (fun w : Inputs d ι × ℝ => f w.1 w.2)) :
    Measurable (fun z => ∫ y, f z y ∂A.law z) := by
  simp_rw [A.law_average]
  exact ((A.density_measurable.mul hf).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict d.I)).measurable

def entropy (z : Inputs d ι) := ∫ y, log (A.density z y) ∂A.law z

theorem entropy_measurable : Measurable A.entropy :=
  A.law_measurable (f := fun z y => log (A.density z y)) A.density_measurable.log

theorem weight_measurable :
    Measurable (fun w : Inputs d ι × ℝ => A.weight w.1 w.2) := by
  have h := d.measurable_normalized
  exact (h.comp (by fun_prop : Measurable
    (fun w : Inputs d ι × ℝ => ((w.1.1:ℝ),w.1.2.2,w.2)))).div
    ((A.mean_measurable h).comp measurable_fst)

theorem raw_measurable :
    Measurable (fun w : Inputs d ι × ℝ => rawPrice φ w.1 w.2) :=
  (measurable_trial (dx ∘ φ)).div (by fun_prop)

theorem tilt_measurable : Measurable (A.tiltMean φ) :=
  A.law_measurable (f := fun z y => A.weight z y * rawPrice φ z y)
    (A.weight_measurable.mul (raw_measurable φ))

theorem horizontal_measurable :
    Measurable (fun w : Inputs d ι × ℝ => A.horizontal φ w.1 w.2) := by
  have hm : Measurable (fun w : Inputs d ι × ℝ => d.localRate w.1) :=
    d.ma.comp (by fun_prop)
  exact (hm.mul A.weight_measurable).sqrt.mul
    ((raw_measurable φ).sub ((A.tilt_measurable φ).comp measurable_fst))

theorem vertical_measurable :
    Measurable (fun w : Inputs d ι × ℝ => A.vertical φ w.1 w.2) :=
  ((measurable_trial (dy ∘ φ)).sub (measurable_const.mul (P.my.comp (by fun_prop)))).div
    (by fun_prop)

def dissipationMean (z : Inputs d ι) := ∫ y, A.dissipation φ z y ∂A.law z

theorem dissipation_measurable : Measurable (A.dissipationMean φ) := by
  apply A.law_measurable (f := A.dissipation φ)
  have hm : Measurable (fun w : Inputs d ι × ℝ => ((w.1.1:ℝ),w.1.2.2,w.2)) := by fun_prop
  exact (measurable_const.sub (d.mrho.comp hm).norm).mul
    (((A.horizontal_measurable φ).pow_const 2).add
      (((d.meta'.comp hm).mul (A.vertical_measurable φ)).pow_const 2))

theorem dissipation_nonneg (z : Inputs d ι) : 0 ≤ A.dissipationMean φ z := by
  apply integral_nonneg_of_ae
  filter_upwards [A.supported z] with y hy
  exact mul_nonneg (d.gap_bounds (w := (z.1,z.2.2,y))
    ⟨Ioc_subset_Icc_self z.1.property,hy⟩).1.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Stage
end
end LSV.Calibration.V5
