/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ClockIntegral
import LSV.Interval.PlanarExistence

/-!
# Choice of the clock from a single calibrated solution

The rate is one plus the mean of the sum of absolute values of the
four generator coefficients. Integrability is enough. Values on
exceptional time slices are immaterial and chosen measurably.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

namespace Model
variable (d : Model) (p : Cylinder → ℝ)

def entries : Fin 4 → Point → ℝ :=
  ![d.variance p,d.cross p,fun w => d.eta w^2,d.b]

def budget (w : Point) := ∑ i, ‖d.entries p i w‖

theorem entry_bound (i : Fin 4) (w : Point) : ‖d.entries p i w‖ ≤ d.budget p w :=
  Finset.single_le_sum (f := fun j => ‖d.entries p j w‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

theorem entries_measurable (hp : Measurable p) (i : Fin 4) :
    Measurable (d.entries p i) := by
  have hv := (d.measurable_effective hp).comp measurable_cylinderPoint
  fin_cases i
  · exact hv
  · exact (d.mrho.mul d.meta').mul hv.sqrt
  · exact d.meta'.pow_const (2 : ℕ)
  · exact d.mb

end Model

theorem InteriorEquation.entries (h : InteriorEquation P μ Q p C) (i : Fin 4) :
    Integrable (d.entries p i) (d.occupation p) := by
  obtain ⟨hv,hb,he,hc⟩ := h.coefficients
  fin_cases i
  · exact hv
  · exact hc
  · exact he
  · exact hb

theorem InteriorEquation.coefficient_clock (h : InteriorEquation P μ Q p C) :
    ∃ c : Clock, ∀ᵐ t ∂d.clock, ∀ i : Fin 4,
      Integrable (fun z => d.entries p i (t,z)) (C t : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖d.entries p i (t,z)‖ ∂(C t : Measure (ℝ × ℝ))) ≤ c.speed t := by
  have hm : Measurable (d.budget p) :=
    Finset.measurable_fun_sum _ fun i _ => (d.entries_measurable p h.measurable i).norm
  have hi : Integrable (d.budget p) (d.occupation p) :=
    integrable_finsetSum _ fun i _ => (h.entries i).norm
  obtain ⟨hs,hg,_⟩ := d.disintegrate h.measurable h.nonnegative h.density hm hi
  let G := (Icc 0 d.T).indicator (sliceAverage C (d.budget p))
  have hG : Integrable G volume := hg.integrable_indicator measurableSet_Icc
  have ha := hG.aestronglyMeasurable
  let c : Clock := ⟨fun t => |ha.mk G t|,ha.measurable_mk.norm,
    (hG.congr ha.ae_eq_mk).abs,fun _ => abs_nonneg _⟩
  refine ⟨c,?_⟩
  filter_upwards [hs,ae_restrict_of_ae ha.ae_eq_mk,ae_restrict_mem measurableSet_Icc]
    with t ht he ht'
  intro i
  have hj : Integrable (fun z => d.entries p i (t,z)) (C t : Measure (ℝ × ℝ)) :=
    ht.mono' ((d.entries_measurable p h.measurable i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z => d.entry_bound p i (t,z))
  refine ⟨hj,(integral_mono hj.norm ht (fun z => d.entry_bound p i (t,z))).trans ?_⟩
  change sliceAverage C (d.budget p) t ≤ 1 + |ha.mk G t|
  rw [← he,show G t = _ from indicator_of_mem ht' _]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

namespace Clock
variable (c : Clock)

def field (a : Point → ℝ) (w : Point) :=
  a (c.change.symm w.1,w.2) / c.speed (c.change.symm w.1)

theorem field_measurable {a : Point → ℝ} (ha : Measurable a) : Measurable (c.field a) :=
  (ha.comp ((c.change.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)).div
    (c.speed_measurable.comp (c.change.symm.continuous.measurable.comp measurable_fst))

theorem normalized {a : Point → ℝ} {ν : ProbabilityMeasure (ℝ × ℝ)} {s : ℝ}
    (hi : Integrable (fun z => a (c.change.symm s,z)) (ν : Measure (ℝ × ℝ)))
    (hh : (∫ z, ‖a (c.change.symm s,z)‖ ∂(ν : Measure (ℝ × ℝ))) ≤ c.speed (c.change.symm s)) :
    Integrable (fun z => c.field a (s,z)) (ν : Measure (ℝ × ℝ)) ∧
    (∫ z, ‖c.field a (s,z)‖ ∂(ν : Measure (ℝ × ℝ))) ≤ 1 := by
  refine ⟨hi.div_const (c.speed (c.change.symm s)),?_⟩
  simp only [field,norm_div,Real.norm_of_nonneg (c.speed_pos _).le]
  rw [integral_div]
  exact (div_le_one (c.speed_pos _)).mpr hh

end Clock
end
end LSV.Interval
