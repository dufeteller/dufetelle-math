/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LateDensity
import LSV.Interval.RootTesting

/-!
# Both directions of the zero-extended approximate root

The score is multiplied by the density before extending it. The
identity for the r-th power is valid even where the density vanishes.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def Direction (v : ℝ × ℝ) (u : ℕ → Cylinder → ℝ) : Prop :=
  (v = (1,0) ∧ u = S.X q) ∨ (v = (0,1) ∧ u = S.Y)

def rawField (u : ℕ → Cylinder → ℝ) (n : ℕ) :=
  d.extended (fun z => S.density q n z * u n z)

def rootField (u : ℕ → Cylinder → ℝ) (r : ℝ) (n : ℕ) (w : Point) :=
  rootGradient (1/r) (d.extended (S.density q n) w) (S.rawField q u n w)

theorem rootField_measurable (hu : S.Direction q v u) (n : ℕ) :
    Measurable (S.rootField q u r n) := by
  have hm : Measurable (u n) := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact S.measurable_X q n
    · exact S.measurable_Y n
  have hp := S.measurable q n
  exact (measurable_const.mul ((d.extended_measurable hp).pow_const (1/r-1))).mul
    (d.extended_measurable (hp.mul hm))

theorem rootField_bound (hu : S.Direction q v u) (hr : 1 < r) (hδ : 0 < δ)
    (n : ℕ) (w : Point) (ht : δ ≤ w.1) :
    |S.rootField q u r n w| ^ r ≤
      ((1/r)^r / δ^r) * d.extended (S.scoreDensity q r n) w := by
  have hr' := zero_lt_one.trans hr
  by_cases hb : w.2 ∈ d.band
  · let z : Cylinder := ((w.1,w.2.1),w.2.2)
    have hp := S.nonnegative q n z
    have hh : δ^r * |u n z|^r ≤ S.momentField q r n z := by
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
    rw [rootGradient_power_identity r (S.density q n z) (u n z) _ hr hp rfl]
    rw [div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos hδ r)]
    have hk : 0 ≤ (1/r)^r := by positivity
    convert mul_le_mul_of_nonneg_left hh (mul_nonneg hk hp) using 1 <;> ring
  simp [rootField,rawField,Model.extended,hb,rootGradient,Real.zero_rpow hr'.ne']

theorem rootField_budget (hu : S.Direction q v u) (hr : 1 < r) (hδ : 0 < δ)
    (hb : S.ScoreBudget q r) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      MemLp (S.rootField q u r n) (ENNReal.ofReal r) (d.slab δ) ∧
      Integrable (fun w => |S.rootField q u r n w|^r) (d.slab δ) ∧
      (∫ w, |S.rootField q u r n w|^r ∂d.slab δ) ≤ E := by
  obtain ⟨C,hC⟩ := hb
  let k := (1/r)^r / δ^r
  have hr' := zero_lt_one.trans hr
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨k * max C 0,mul_nonneg hk (le_max_right _ _),fun n => ?_⟩
  have hi := d.extended_integrable (hC n).1
  have h₀ := d.extended_nonnegative (S.scoreDensity_nonneg q r n)
  have hl := d.slab_le hδ.le
  have hle := (d.slab_times δ).mono fun w ht => S.rootField_bound q hu hr hδ n w ht.1
  have hm := S.rootField_measurable (r := r) q hu n
  have hj := (hi.mono_measure hl).const_mul k
  have hg : Integrable (fun w => |S.rootField q u r n w|^r) (d.slab δ) :=
    hj.mono_nonneg (hm.norm.pow_const r).aestronglyMeasurable
      (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _) hle
  refine ⟨memLp_of_integrable_abs_rpow _ _ hr' hm.aestronglyMeasurable hg,hg,
    (integral_mono_ae hg hj hle).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (integral_mono_measure hl (ae_of_all _ h₀) hi).trans
  rw [d.extended_integral]
  exact (hC n).2.trans (le_max_left _ _)

end Approximation
end
end LSV.Interval
