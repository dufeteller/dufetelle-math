/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Physical
import LSV.Interval.SobolevExistence

/-!
# Space-time weak derivatives of roots of the approximating densities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)

open LSV.Interval (Model Cylinder score_variation root_testing)
variable {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ} {r δ : ℝ}

def Direction (v : ℝ × ℝ) (u : ℕ → Cylinder → ℝ) : Prop :=
  (v = (1,0) ∧ u = F.X) ∨ (v = (0,1) ∧ u = F.V)

def rawField (u : ℕ → Cylinder → ℝ) (n : ℕ) :=
  d.scalarModel.extended (fun z => F.density n z * u n z)

def rootField (u : ℕ → Cylinder → ℝ) (r : ℝ) (n : ℕ) (w : Point) :=
  rootGradient (1/r) (d.scalarModel.extended (F.density n) w) (F.rawField u n w)

theorem rootField_measurable (hu : F.Direction v u) (n : ℕ) :
    Measurable (F.rootField u r n) := by
  have hm : Measurable (u n) := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact F.measurable_X n
    · exact F.measurable_V n
  have hp := F.measurable n
  exact (measurable_const.mul ((d.scalarModel.extended_measurable hp).pow_const (1/r-1))).mul
    (d.scalarModel.extended_measurable (hp.mul hm))

theorem rootField_bound (hu : F.Direction v u) (hr : 1 < r) (hδ : 0 < δ)
    (n : ℕ) (w : Point) (ht : δ ≤ w.1) :
    |F.rootField u r n w| ^ r ≤
      ((1/r)^r / δ^r) * d.scalarModel.extended (F.scoreDensity r n) w := by
  have hr' := zero_lt_one.trans hr
  by_cases hb : w.2 ∈ d.scalarModel.band
  · let z : Cylinder := ((w.1,w.2.1),w.2.2)
    have hp := F.nonnegative n z
    have hh : δ^r * |u n z|^r ≤ F.power r n z := by
      calc
        _ ≤ |z.1.1 * u n z|^r := by
          rw [abs_mul,abs_of_pos (show 0 < z.1.1 from hδ.trans_le ht),
            Real.mul_rpow (hδ.trans_le ht).le (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow hδ.le ht hr'.le)
            (rpow_nonneg (abs_nonneg _) _)
        _ ≤ _ := by
          rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _)
          · exact le_add_of_nonneg_left (rpow_nonneg (abs_nonneg _) _)
    simp only [rootField,rawField,Model.extended,indicator_of_mem hb,Model.slice,scoreDensity]
    rw [rootGradient_power_identity r (F.density n z) (u n z) _ hr hp rfl]
    rw [div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos hδ r)]
    have hk : 0 ≤ (1/r)^r := by positivity
    convert mul_le_mul_of_nonneg_left hh (mul_nonneg hk hp) using 1 <;> ring
  simp [rootField,rawField,Model.extended,hb,rootGradient,Real.zero_rpow hr'.ne']

theorem rootField_budget (hu : F.Direction v u) (hr : 1 < r) (hδ : 0 < δ)
    (hb : B.Allows r) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      MemLp (F.rootField u r n) (ENNReal.ofReal r) (d.scalarModel.slab δ) ∧
      Integrable (fun w => |F.rootField u r n w|^r) (d.scalarModel.slab δ) ∧
      (∫ w, |F.rootField u r n w|^r ∂d.scalarModel.slab δ) ≤ E := by
  obtain ⟨C,hC⟩ := F.score_budget hb
  let k := (1/r)^r / δ^r
  have hr' := zero_lt_one.trans hr
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨k * max C 0,mul_nonneg hk (le_max_right _ _),fun n => ?_⟩
  have hi := d.scalarModel.extended_integrable (hC n).1
  have h₀ := d.scalarModel.extended_nonnegative (fun z => mul_nonneg (F.nonnegative n z) (F.power_nonneg r n z))
  have hl := d.scalarModel.slab_le hδ.le
  have hle := (d.scalarModel.slab_times δ).mono fun w ht => F.rootField_bound hu hr hδ n w ht.1
  have hm := F.rootField_measurable (r := r) hu n
  have hj := (hi.mono_measure hl).const_mul k
  have hg : Integrable (fun w => |F.rootField u r n w|^r) (d.scalarModel.slab δ) :=
    hj.mono_nonneg (hm.norm.pow_const r).aestronglyMeasurable
      (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _) hle
  refine ⟨memLp_of_integrable_abs_rpow _ _ hr' hm.aestronglyMeasurable hg,hg,
    (integral_mono_ae hg hj hle).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (integral_mono_measure hl (ae_of_all _ h₀) hi).trans
  rw [d.scalarModel.extended_integral]
  exact (hC n).2.trans (le_max_left _ _)

theorem direction_slice (hu : F.Direction v u) (hr : 1 < r)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T)
    (hq : SectionDerivative univ (fun x => Y.q.q (t,x)) (fun x => Y.q.q (t,x)*Y.S (t,x)))
    (hs : Integrable (Model.slice (F.scoreDensity r n) t) d.scalarModel.plane) :
    Integrable (fun z => F.rawField u n (t,z)) volume ∧
    HasWeakDirectionalDerivative (fun z => d.scalarModel.extended (F.density n) (t,z))
      (fun z => F.rawField u n (t,z)) v := by
  let p := F.density n
  obtain ⟨hi,hm⟩ := F.joint_slice n ht
  obtain ⟨hx,hy,_⟩ := score_variation ht.1 hr
    (p := Model.slice p t) (fun _ => F.nonnegative _ _) hi hm
    (Model.slice_measurable (F.measurable_X n) t)
    (Model.slice_measurable (F.measurable_V n) t) hs
  have hb : Integrable (Model.slice (fun z => p z * u n z) t) d.scalarModel.plane := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hx
    · exact hy
  have hh := (Model.extended_slice hb).1
  refine ⟨hh,(Model.extended_slice hi).1.locallyIntegrable,hh.locallyIntegrable,?_⟩
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact F.weak_price n ht hq hx
  · exact F.weak_factor n ht hy

theorem direction_budget (hu : F.Direction v u) (hr : 1 < r)
    (hδ : 0 < δ) (hb : B.Allows r) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ n, MemLp (F.rootField u r n) (ENNReal.ofReal r) (d.scalarModel.slab δ)) ∧
      (∀ n, (∫ w, |F.rootField u r n w|^r ∂d.scalarModel.slab δ) ≤ E) ∧
      ∀ ψ : smoothCompactSpaceTimeTests, ∀ᶠ n in atTop,
        (∫ w, F.rootField u r n w * ψ w ∂d.scalarModel.slab δ) =
          -(∫ w, (d.scalarModel.extended (F.density n) w)^(1/r) *
            spaceTimeTestSpatialDerivative v ψ w ∂d.scalarModel.slab δ) := by
  obtain ⟨E,hE,hg⟩ := F.rootField_budget hu hr hδ hb
  refine ⟨E,hE,fun n => (hg n).1,fun n => (hg n).2.2,fun ψ => ?_⟩
  obtain ⟨C,hC⟩ := F.score_budget hb
  filter_upwards with n
  have hp := d.scalarModel.extended_integrable (F.integrable_density n)
  refine root_testing (D := F.rawField u n) hr
    (hp.mono_measure (d.scalarModel.slab_le hδ.le)) (d.scalarModel.extended_nonnegative (F.nonnegative n))
    ?_ (hg n).1 (hg n).2.1 ψ
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := δ) (b := d.T)),
    ae_mono (d.scalarModel.late_le hδ.le) (d.scalarModel.slice_integrable (hC n).1),
    ae_mono (d.scalarModel.late_le hδ.le) Y.sections] with t ht hs hq
  exact F.direction_slice hu hr n ⟨hδ.trans_le ht.1,ht.2⟩ hq hs

end Sequence
end
end LSV.Calibration.V5
