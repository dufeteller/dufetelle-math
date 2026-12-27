/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredTesting

/-!
# Recovering every smooth price section at almost every date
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


theorem gap_window (hu : Regular u) (hf : Regular f) (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ z in Prod.fst ⁻¹' A, u z.2*L.centered (R f) n z ∂base D P μ) =
      ∫ t in A, L.gap n u f t ∂times D.T := by
  obtain ⟨B,hB⟩ := hf.bound
  obtain ⟨C,hC⟩ := hu.bound
  have he {v : Site → ℝ} (hv : Measurable v) (hb : ∀ z, ‖v z‖ ≤ B) :
      Integrable (fun z => u z.2*v z) (base D P μ) :=
    Integrable.of_bound ((hu.1.continuous.measurable.comp measurable_snd).mul hv).aestronglyMeasurable
      (C*B) (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul (hC _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
  have hr := R_meas hf.1.continuous.measurable
  have h₀ := he (hr.comp (F (L.σ n)).sample_meas) (fun _ => R_bound hB _)
  have h₁ := he (L.average_meas hr) (L.average_bound (R_bound hB))
  let k := ofCompactSupport u hu.1.continuous hu.2
  let l := ofCompactSupport f hf.1.continuous hf.2
  have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (product k l)
  have h₂ : Integrable ((F (L.σ n)).trace u f) (times D.T) :=
    (hc.comp_continuousOn (F (L.σ n)).h.continuous).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₃ : Integrable (L.trace u f) (times D.T) :=
    (hc.comp L.continuous).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [Function.comp_def] at h₀
  simp only [centered,mul_sub,gap,observation]
  rw [integral_sub h₀.integrableOn h₁.integrableOn,integral_sub h₂.integrableOn h₃.integrableOn,
    L.window_average hA hu hf,window_step _ hA hu hf]

theorem gap_section (hu : Regular u) (hf : Regular f) (n : ℕ) :
    ∀ᵐ t ∂times D.T, (∫ y, weight F (L.centered (R f)) n (t,y)*u y) =
      L.gap n u f t := by
  have hg := Compensation.test_int ((L.centered_R hf).integrable F n) hu
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg.integral_prod_left
    (L.gap_integrable hu hf n) ?_
  intro A hA _
  rw [← L.gap_window hu hf n hA,← integral_indicator (measurable_fst hA),
    ((F 0).transfer _).2,Sequence.base_plane,← integral_indicator hA]
  let d (z : Site) := weight F (L.centered (R f)) n z*u z.2
  refine Eq.trans ?_ (b := ∫ z, (Prod.fst ⁻¹' A).indicator d z ∂Fisher.plane D.T) ?_
  · rw [Fisher.plane,integral_prod _ (show Integrable ((Prod.fst ⁻¹' A).indicator d)
        ((Fisher.times D.T).prod volume) from hg.indicator (measurable_fst hA))]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h : s ∈ A <;> simp [indicator,d,h]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h : z.1 ∈ A <;> simp [indicator,h,d,weight,price]
    ring

end Young

end FirstMoment

end
end LSV.Calibration.CIR
