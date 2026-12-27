/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungControl

/-!
# Preservation of the mean coordinate through the limit in (38)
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


def probe (n : ℕ) : BoundedContinuousFunction ((ℝ × ℝ) × Sample) ℝ :=
  (Sample.defect n (Nat.cast_nonneg _)).compContinuous ⟨Prod.snd,continuous_snd⟩

theorem vanishing (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Tendsto (fun n => ∫ p, probe n p ∂L.mix) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := D.pos
  have hh := Step.estimate_thirty_seven D P L.toNarrow.initial_nonnegative hi
    (by positivity : 0 < (ε/2)/D.T)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with n hn
  have hp : (0:ℝ) ≤ ∫ p, probe n p ∂L.mix := integral_nonneg fun p =>
    le_min (sub_nonneg.mpr (p.2.bound n (Nat.cast_nonneg _))) zero_le_one
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  refine lt_of_le_of_lt (b := D.T*((ε/2)/D.T)) ?_ (by
    rw [mul_div_cancel₀ _ ht.ne']; linarith)
  refine le_of_tendsto (L.equation_thirty_eight (probe n)) (Eventually.of_forall fun j => ?_)
  exact (F (L.σ j)).defect_control L.toNarrow.initial_nonnegative (Nat.cast_nonneg _)
    (fun t h => (hn _ _ t h).le)

theorem no_loss (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, ∀ᵐ a ∂L.Y z, a.mean = a.absMoment := by
  let f := fun p : (ℝ × ℝ) × Sample => p.2.loss
  have ht (p : (ℝ × ℝ) × Sample) : Tendsto (fun n => probe n p) atTop (𝓝 (f p)) :=
    p.2.defect_limit
  have hm : Measurable f := measurable_of_tendsto_metrizable
    (fun n => (probe n).continuous.measurable) (tendsto_pi_nhds.mpr ht)
  have hn : 0 ≤ᵐ[L.mix] f := ae_of_all _ fun p => p.2.loss_nonnegative
  have hf : Integrable f L.mix := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg p.2.loss_nonnegative]
      exact min_le_right ..)
  have he : (∫ p, f p ∂L.mix) = 0 := by
    refine tendsto_nhds_unique (f := fun n => ∫ p, probe n p ∂L.mix) ?_ (L.vanishing hi)
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (probe n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ ht)
    have h : 0 ≤ probe n p :=
      le_min (sub_nonneg.mpr (p.2.bound n (Nat.cast_nonneg _))) zero_le_one
    rw [Real.norm_of_nonneg h]
    exact min_le_right ..
  have hh := Measure.ae_ae_of_ae_compProd ((integral_eq_zero_iff_of_nonneg_ae hn hf).mp he)
  exact hh.mono (fun _ hz => hz.mono fun a ha => a.loss_zero ha)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
