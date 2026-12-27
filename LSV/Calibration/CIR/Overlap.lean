/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityLaw

/-!
# Truncating the common mass of translated price densities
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


def overlap (R d : ℝ) (z : ℝ × ℝ) :=
  (Ioc (-R) R).indicator (fun x => min R (min (F.q.q (z.1,x)) (F.q.q (z.1,x+d)))) z.2

theorem overlap_measurable (R d : ℝ) : Measurable (F.overlap R d) := by
  have hm := (measurable_const (a := R)).min
    (F.q.measurable.min (F.q.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const d))))
  exact hm.indicator (measurable_snd measurableSet_Ioc)

theorem overlap_bounds {R : ℝ} (hR : 0 < R) (d : ℝ) (t : D.Time) (x : ℝ) :
    0 ≤ F.overlap R d (t,x) ∧ F.overlap R d (t,x) ≤ F.q.q (t,x) ∧
      F.overlap R d (t,x) ≤ F.q.q (t,x+d) ∧
      F.overlap R d (t,x) ≤ (Ioc (-R) R).indicator (fun _ => R) x := by
  have h := (F.q.positive _ t.2 x).le
  have h' := (F.q.positive _ t.2 (x+d)).le
  by_cases hx : x ∈ Ioc (-R) R
  · simp only [overlap,indicator_of_mem hx]
    exact ⟨le_min hR.le (le_min h h'),(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _),min_le_left _ _⟩
  simp only [overlap,indicator_of_notMem hx]
  exact ⟨le_rfl,h,h',le_rfl⟩

def common (R d t : ℝ) := ∫ x, F.overlap R d (t,x)

theorem common_measurable (R d : ℝ) : Measurable (F.common R d) :=
  ((F.overlap_measurable R d).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem overlap_integrable {R : ℝ} (hR : 0 < R) (d : ℝ) (t : D.Time) :
    Integrable (fun x => F.overlap R d (t,x)) volume :=
  (F.q.integrable _ t.2).mono'
    ((F.overlap_measurable R d).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (F.overlap_bounds hR d t x).1).trans_le
      (F.overlap_bounds hR d t x).2.1)

theorem common_bounds {R : ℝ} (hR : 0 < R) (d : ℝ) (t : D.Time) :
    F.common R d t ∈ Icc 0 1 :=
  ⟨integral_nonneg (fun x => (F.overlap_bounds hR d t x).1),
    (integral_mono (F.overlap_integrable hR d t) (F.q.integrable _ t.2)
      (fun x => (F.overlap_bounds hR d t x).2.1)).trans_eq (F.q.mass _ t.2)⟩

theorem common_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {R d : ι → ℝ} (hr : ∀ᶠ i in l, 0 < R i) (t : D.Time) {g : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun i => F.overlap (R i) (d i) (t,x)) l (𝓝 (g x))) :
    Tendsto (fun i => F.common (R i) (d i) t) l (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => F.q.q (t,x))
    (hr.mono fun i hi => (F.overlap_integrable hi _ t).aestronglyMeasurable)
    ?_ (F.q.integrable _ t.2) (ae_of_all _ h)
  exact hr.mono fun i hi => ae_of_all _ fun x =>
    (Real.norm_of_nonneg (F.overlap_bounds hi (d i) t x).1).trans_le
      (F.overlap_bounds hi (d i) t x).2.1

theorem common_large (t : D.Time) :
    Tendsto (fun R => F.common R 0 t) atTop (𝓝 1) := by
  rw [← F.q.mass _ t.2]
  apply F.common_limit (eventually_gt_atTop 0) t
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (-x),eventually_ge_atTop x,eventually_ge_atTop
    (F.q.q (t,x))] with R hn hx hq
  have hm : x ∈ Ioc (-R) R := ⟨by linarith,hx⟩
  simp only [overlap,indicator_of_mem hm,add_zero,min_self,min_eq_right hq]

theorem common_small {R : ℝ} (hR : 0 < R) (t : D.Time) :
    Tendsto (fun d => F.common R d t) (𝓝[≥] 0) (𝓝 (F.common R 0 t)) := by
  apply F.common_limit (Eventually.of_forall (fun _ => hR)) t
  intro x
  have hc : Continuous (fun d : ℝ => F.q.q (t,x+d)) :=
    ((D.target P).scalar_regular F.equation F.q).joint.comp_continuous
      (continuous_const.prodMk (continuous_const.add continuous_id)) (fun _ => ⟨t.2,mem_univ _⟩)
  by_cases hx : x ∈ Ioc (-R) R
  · simp only [overlap,indicator_of_mem hx]
    exact (continuous_const.min (continuous_const.min hc)).continuousWithinAt
  simp only [overlap,indicator_of_notMem hx]
  exact tendsto_const_nhds

end Sequence

end
end LSV.Calibration.CIR
