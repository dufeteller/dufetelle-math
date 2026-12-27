/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredBalance

/-!
# Testing both disintegrations on arbitrary Borel sets of dates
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

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}


variable {A : Set ℝ}

def windowTest (A : Set ℝ) (u f : ℝ → ℝ) (z : Cylinder) :=
  A.indicator (fun _ => (1 : ℝ)) z.1.1 * (u z.1.2*f z.2)

theorem window_bound (hA : MeasurableSet A) (hu : Regular u) (hf : Regular f) :
    Measurable (windowTest A u f) ∧ ∃ K : ℝ, ∀ z, ‖windowTest A u f z‖ ≤ K := by
  obtain ⟨B,hB⟩ := hu.bound
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨((measurable_const.indicator hA).comp (measurable_fst.comp measurable_fst)).mul
    ((hu.1.continuous.measurable.comp (measurable_snd.comp measurable_fst)).mul
      (hf.1.continuous.measurable.comp measurable_snd)),B*C,fun z => ?_⟩
  have hb := (norm_nonneg _).trans (hB 0)
  have hc := (norm_nonneg _).trans (hC 0)
  by_cases hz : z.1.1 ∈ A
  · rw [windowTest,indicator_of_mem hz,one_mul,norm_mul]
    exact mul_le_mul (hB _) (hC _) (norm_nonneg _) hb
  simp only [windowTest,indicator_of_notMem hz,zero_mul,norm_zero]
  positivity

theorem window_time (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)) (hA : MeasurableSet A)
    (u f : ℝ → ℝ) :
    (∫ t, ∫ w, windowTest A u f ((t,w.1),w.2) ∂(ν t : Measure (ℝ × ℝ)) ∂(D.model P).clock) =
      ∫ t in A, ∫ w, u w.1*f w.2 ∂(ν t : Measure (ℝ × ℝ)) ∂times D.T := by
  rw [show (D.model P).clock = times D.T from (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm,
    ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ A <;> simp [windowTest,ht]

theorem window_step (V : Step D P μ n) (hA : MeasurableSet A) (hu : Regular u) (hf : Regular f) :
    (∫ z in Prod.fst ⁻¹' A, u z.2*R f (V.sample z) ∂base D P μ) =
      ∫ t in A, V.trace u f t ∂times D.T := by
  obtain ⟨hm,K,hK⟩ := window_bound hA hu hf
  have hi := V.h.density.1.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hK)
  refine Eq.trans ?_ ((V.transfer_eq hi).trans (window_time V.law hA u f))
  rw [← integral_indicator (measurable_fst hA)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z.1 ∈ A
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' A from hz)]
    simp only [windowTest,indicator_of_mem hz,one_mul,integral_const_mul]
    rfl
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' A from hz)]
    simp [windowTest,hz]

theorem window_average (hA : MeasurableSet A) (hu : Regular u) (hf : Regular f) :
    (∫ z in Prod.fst ⁻¹' A, u z.2*L.average (R f) z ∂base D P μ) =
      ∫ t in A, L.trace u f t ∂times D.T := by
  obtain ⟨hm,K,hK⟩ := window_bound hA hu hf
  have hi : Integrable (windowTest A u f) L.spaceTime :=
    Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hK)
  refine Eq.trans ?_ ((L.time_test hm hi).trans (window_time L.law hA u f))
  rw [← L.barycentre_eq] at hi ⊢
  rw [Measure.integral_compProd hi,← integral_indicator (measurable_fst hA)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z.1 ∈ A
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' A from hz)]
    simp only [windowTest,indicator_of_mem hz,one_mul,integral_const_mul]
    obtain ⟨B,hB⟩ := hf.bound
    rw [Kernel.integral_comp (show Integrable f (L.barycentre z) from
      Integrable.of_bound hf.1.continuous.aestronglyMeasurable _ (ae_of_all _ hB))]
    rfl
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' A from hz)]
    simp [windowTest,hz]

end Young

end FirstMoment

end
end LSV.Calibration.CIR
