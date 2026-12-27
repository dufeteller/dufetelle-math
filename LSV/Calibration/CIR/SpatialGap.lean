/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Smoothing
import LSV.Calibration.CIR.StripTranslation

/-!
# Spatial translation distances after extension across the degenerate edge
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


def planeDensity (n : ℕ) (s : ℝ) (z : ℝ × ℝ) :=
  (D.model P).extended (F.density n) (s,z)

theorem planeDensity_eq (n : ℕ) (t : D.Time) (x y : ℝ) :
    F.planeDensity n t (x,y) = F.q.q (t,x) *
      (Ioi (0:ℝ)).indicator ((F.A n).slice (F.input n t x)).u y := by
  by_cases hy : 0 < y
  · have hb : (x,y) ∈ (D.model P).band := ⟨mem_univ _,hy⟩
    rw [planeDensity,Model.extended,indicator_of_mem hb,Model.slice,
      F.density_eq n t.2 _ hy,indicator_of_mem (mem_Ioi.mpr hy)]
  · have hb : (x,y) ∉ (D.model P).band := fun h => hy h.2
    rw [planeDensity,Model.extended,indicator_of_notMem hb,indicator_of_notMem
      (show y ∉ Ioi (0:ℝ) from hy),mul_zero]

theorem planeDensity_integrable (n : ℕ) (t : D.Time) :
    Integrable (F.planeDensity n t) volume := by
  have hi := (F.joint_slice n t.2).1
  rw [Model.plane_eq] at hi
  exact (integrable_indicator_iff (D.model P).band_measurable).mpr hi

def gap (n : ℕ) (v : ℝ × ℝ) (s : ℝ) :=
  ∫ z, |F.planeDensity n s (z+v) - F.planeDensity n s z|

theorem gap_measurable (n : ℕ) : Measurable (Function.uncurry (F.gap n)) := by
  let g (w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) :=
    |F.planeDensity n w.1.2 (w.2+w.1.1) - F.planeDensity n w.1.2 w.2|
  have hm := (D.model P).extended_measurable (F.measurable n)
  have hg : Measurable g := by
    have ht : Measurable (fun w : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => w.1.2) :=
      measurable_snd.comp measurable_fst
    exact continuous_abs.measurable.comp ((hm.comp (ht.prodMk
      (measurable_snd.add (measurable_fst.comp measurable_fst)))).sub
        (hm.comp (ht.prodMk measurable_snd)))
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem gap_bounds (n : ℕ) (v : ℝ × ℝ) (t : D.Time) :
    F.gap n v t ∈ Icc 0 2 := by
  let p := F.planeDensity n t
  have hp := F.planeDensity_integrable n t
  have hn (z) : 0 ≤ p z := (D.model P).extended_nonnegative (F.nonnegative n) _
  obtain ⟨hi,he⟩ := global_spatial_translation_integrable p hp v
  refine ⟨integral_nonneg (fun _ => abs_nonneg _),
    (integral_mono (hi.sub hp).abs (hi.fun_add hp) (fun z => ?_)).trans ?_⟩
  · exact abs_sub_le_iff.mpr ⟨by linarith [hn z],by linarith [hn (z+v)]⟩
  rw [integral_add hi hp,he]
  exact (add_le_add (F.extended_mass n t) (F.extended_mass n t)).trans_eq (by norm_num)

theorem gap_integrable (n : ℕ) (v : ℝ × ℝ) {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T) :
    IntegrableOn (F.gap n v) (Icc τ D.T) := by
  have hm : Measurable (F.gap n v) := (F.gap_measurable n).comp
    (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable 2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hb := F.gap_bounds n v ⟨t,hτ.1.trans_le ht.1,ht.2⟩
  exact (Real.norm_of_nonneg hb.1).trans_le hb.2

end Sequence

end
end LSV.Calibration.CIR
