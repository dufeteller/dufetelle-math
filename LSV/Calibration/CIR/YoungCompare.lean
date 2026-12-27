/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungWeights

/-!
# Comparison with continuous approximations on admissible states
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}


open Rigidity (Admissible)

theorem bound_average {μ : Measure Sample} [IsProbabilityMeasure μ]
    (ha : ∀ᵐ a ∂μ, Admissible a.state)
    (hm : Measurable g) (hb : ∀ a, ‖g a‖ ≤ C) (f e : BoundedContinuousFunction Sample ℝ)
    (he : ∀ a : Sample, Admissible a.state → ‖g a-f a‖ ≤ e a) :
    ‖(∫ a, g a ∂μ) - ∫ a, f a ∂μ‖ ≤ ∫ a, e a ∂μ := by
  have hi := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all μ hb)
  rw [← integral_sub hi (f.integrable _)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi.sub (f.integrable _)).norm (e.integrable _) (ha.mono he))

theorem bound_weighted {β : Measure (ℝ × ℝ)} {u v d : ℝ × ℝ → ℝ} {A B : ℝ}
    (hw : Integrable w β) (hu : Measurable u) (hv : Measurable v) (hd : Measurable d)
    (h₁ : ∀ z, ‖u z‖ ≤ A) (h₂ : ∀ z, ‖v z‖ ≤ B) (h₃ : ∀ z, ‖d z‖ ≤ C)
    (he : ∀ᵐ z ∂β, ‖u z-v z‖ ≤ d z) :
    dist (∫ z, w z*u z ∂β) (∫ z, w z*v z ∂β) ≤ ∫ z, ‖w z‖*d z ∂β := by
  have hi := hw.mul_bdd hu.aestronglyMeasurable (ae_of_all _ h₁)
  have hj := hw.mul_bdd hv.aestronglyMeasurable (ae_of_all _ h₂)
  rw [dist_eq_norm,← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi.sub hj).norm
    (hw.norm.mul_bdd hd.aestronglyMeasurable (ae_of_all _ h₃)) ?_)
  filter_upwards [he] with z hz
  change ‖w z*u z-w z*v z‖ ≤ ‖w z‖*d z
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem dominated (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hm : Measurable g) (hb : ∀ a, ‖g a‖ ≤ C)
    (f e : ℕ → BoundedContinuousFunction Sample ℝ)
    (he : ∀ n (a : Sample), Admissible a.state → ‖g a-f n a‖ ≤ e n a)
    (hc : ∀ n a, ‖e n a‖ ≤ C)
    (hl : ∀ a : Sample, Admissible a.state → Tendsto (fun n => e n a) atTop (𝓝 0)) :
    L.Weak g := by
  intro w hw
  have hv : Tendsto (fun n => ∫ z, ‖w z‖*L.average (e n) z ∂base D P μ) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ∫ z, ‖w z‖*L.average (e n) z ∂base D P μ) atTop
        (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂base D P μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖w z‖*C)
        (fun n => hw.norm.aestronglyMeasurable.mul
          (L.average_meas (e n).continuous.measurable).aestronglyMeasurable)
        (hw.norm.mul_const C) (fun n => ae_of_all _ fun z => ?_) ?_
      · rw [norm_mul,norm_norm]
        exact mul_le_mul_of_nonneg_left (L.average_bound (hc n) z) (norm_nonneg _)
      filter_upwards [L.admissible hi] with z hz
      have hh : Tendsto (fun n => L.average (e n) z) atTop
          (𝓝 (∫ _ : Sample, (0:ℝ) ∂L.Y z)) :=
        tendsto_integral_of_dominated_convergence (fun _ => C)
          (fun n => (e n).continuous.aestronglyMeasurable)
          (integrable_const _) (fun n => ae_of_all _ (hc n)) (hz.mono hl)
      simpa using hh.const_mul ‖w z‖
    simpa using hh
  refine by_approximation fun ε hε => ?_
  obtain ⟨j,hj⟩ := (hv.eventually (gt_mem_nhds hε)).exists
  refine ⟨_,_,L.weighted (f j) w hw,?_,?_⟩
  · refine (bound_weighted hw (L.average_meas hm) (L.average_meas (f j).continuous.measurable)
      (L.average_meas (e j).continuous.measurable) (L.average_bound hb)
      (L.average_bound (f j).norm_coe_le_norm) (L.average_bound (hc j)) ?_).trans hj.le
    exact (L.admissible hi).mono fun _ hz => bound_average hz hm hb _ _ (he j)
  filter_upwards [(L.weighted (e j) _ hw.norm).eventually (gt_mem_nhds hj)] with n hn
  have hs : Measurable (L.observation n) := (F _).sample_meas
  exact (bound_weighted hw (hm.comp hs) ((f j).continuous.measurable.comp hs)
    ((e j).continuous.measurable.comp hs) (fun z => hb _) (fun z => (f j).norm_coe_le_norm _)
    (fun z => hc j _) (ae_of_all _ fun z => he j _ ((F _).admissible z))).trans hn.le

end Young

end FirstMoment

end
end LSV.Calibration.CIR
