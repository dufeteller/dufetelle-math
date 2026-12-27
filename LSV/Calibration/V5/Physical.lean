/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Equation
import LSV.Calibration.V5.Restoration

/-!
# Physical calibration of the selected curve, for any process realizing its marginals
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {ν : ℝ → ProbabilityMeasure (ℝ × ℝ)}

def Data.physical (d : Data) (p : Cylinder → ℝ) :=
  d.scale.restore (d.denominator p)

theorem Data.physical_eq (d : Data) (p : Cylinder → ℝ) (t x y : ℝ) :
    d.a (t,x)*d.V (t,x,y)/d.physical p (t,x) = d.variance p (t,x,y) := by
  have he := d.scale.quotient d.a d.normalized (d.denominator p) t x y
  rw [d.restore_normalized] at he
  exact he

namespace Equation
variable (E : Equation H B μ Q p ν)

include E in
theorem physical_borel : Measurable (d.physical p) ∧ ∀ z, 0 < d.physical p z :=
  ⟨d.scale.borel.mul (d.denom_measurable E.measurable),
    fun _ => mul_pos (d.scale.positive _) (d.denom_positive _ _)⟩

include E in
theorem normalized_moment :
    Integrable (fun z => |d.normalized (point z)|^B.h * p z) d.scalarModel.cylinder := by
  obtain ⟨_,h⟩ := E.limit
  have hi := (d.scalarModel.integrable_occupation E.measurable E.nonnegative
    (Potential.lift P.R) P.growth.1.measurable).mp (h.occupation_R E.measurable E.nonnegative)
  obtain ⟨C,hC,k⟩ := B.moment_growth
  have hm := (((d.measurable_normalized.comp measurable_point).norm.pow_const B.h).mul
    E.measurable).aestronglyMeasurable (μ := d.scalarModel.cylinder)
  refine (hi.const_mul C).mono' hm ?_
  filter_upwards [d.scalarModel.ae_domain] with z hz
  have hp := E.nonnegative z
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (k _ hz) hp

include E in
theorem physical_conditional (hc : B.ScaleIntegrable Q)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hlaw : ∀ᵐ t ∂d.scalarModel.clock, m.map (Z t) = (ν t : Measure (ℝ × ℝ))) :
    ∀ᵐ t ∂d.scalarModel.clock,
      let V := fun o => d.V (t,Z t o)
      let M := fun o => d.physical p (t,(Z t o).1)
      Integrable V m ∧ Integrable M m ∧
        M =ᵐ[m] m[V | MeasurableSpace.comap (fun o => (Z t o).1) inferInstance] := by
  obtain ⟨_,h⟩ := E.limit
  have he := (h.process_moment B E.measurable E.nonnegative m Z hZ
    ((hlaw.and E.slices).mono fun _ ht => ht.1.trans ht.2)).2.2
  filter_upwards [he,hlaw,E.slices,d.scalarModel.ae_clock,hc,
    d.scalarModel.slice_integrable E.normalized_moment] with t ht ht' hs ha hq hi
  let X (o : Ω) := (Z t o).1
  have hx : Measurable X := (hZ t).fst
  have hm : m.map X = (Q t : Measure ℝ) := by
    change m.map (Prod.fst ∘ Z t) = _
    rw [← Measure.map_map measurable_fst (hZ t),ht',← ProbabilityMeasure.toMeasure_map,
      E.price _ (Ioc_subset_Icc_self ha)]
  have hv : Integrable (fun o => |d.normalized (t,Z t o)|^B.h) m := by
    have hf : Measurable (fun z : ℝ × ℝ => |d.normalized (t,z)|^B.h) :=
      (d.measurable_normalized.comp (measurable_const.prodMk measurable_id)).norm.pow_const _
    apply (integrable_map_measure hf.aestronglyMeasurable (hZ t).aemeasurable).mp
    have hp : Measurable (Model.slice p t) := Model.slice_measurable E.measurable t
    rw [ht',hs,Model.sliceLaw,integrable_withDensity_iff_integrable_smul₀'
      hp.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hp₀ (z) : 0 ≤ Model.slice p t z := E.nonnegative _
    simp only [ENNReal.toReal_ofReal (hp₀ _), smul_eq_mul]
    exact hi.congr (ae_of_all _ fun z => mul_comm _ _)
  rw [← hm] at hq
  have hres := restore_conditional (c := fun x => d.scale.c (t,x)) B.one_lt hx
    (d.scale.borel.comp (measurable_const.prodMk measurable_id)) ht.1 ht.2.2 hv hq
  dsimp only
  rw [← d.restore_normalized]
  exact hres

end Equation

theorem equation_exists_smooth (H : Target d) (J : SecondDerivative d)
    (B : Bounds P D) (hμ : P.Initial μ) :
    ∃ (Q : ℝ → ProbabilityMeasure ℝ) (p : Cylinder → ℝ)
      (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)), PriceEquation d.a d.T Q ∧ Equation H B μ Q p ν ∧
        ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Q 0 : Measure ℝ) := by
  obtain ⟨Z,eq,⟨Y⟩,h⟩ := H.scored_coupling J B hμ
  obtain ⟨p,ν,he⟩ := equation_exists H Y hμ eq
  exact ⟨_,p,ν,eq,he,h⟩

end
end LSV.Calibration.V5
