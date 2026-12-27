/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredTraces

/-!
# The centered projected equation satisfies the hypotheses of local compensation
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


variable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hf : Regular f)

def equation (n : ℕ) : Compensation.Equation D.T where
  U := weight F (L.centered (R f)) n
  V := weight F (L.diffusion f) n
  F := weight F (L.centered (R (reaction P f))) n
  H := weight F (L.drift f) n
  mU := (L.centered_R hf).weight_meas F n
  mV := (L.diffusion_bound hf).weight_meas F n
  mF := (L.centered_R (reaction_regular P hf)).weight_meas F n
  mH := (L.drift_bound hf).weight_meas F n
  iU := (L.centered_R hf).integrable F n
  iV := (L.diffusion_bound hf).integrable F n
  iF := (L.centered_R (reaction_regular P hf)).integrable F n
  iH := (L.drift_bound hf).integrable F n
  trace u := L.gap n u f
  section_eq _ hu := L.gap_section hu hf n
  balance _ hu _ ht := L.gap_balance hi hu hf ht n

theorem control (ha : 0 < a) : Compensation.Controlled a (L.equation hi hf) :=
  ⟨(L.centered_R hf).local_bound F ha,(L.diffusion_bound hf).local_bound F ha,
    (L.centered_R (reaction_regular P hf)).local_bound F ha,(L.drift_bound hf).local_bound F ha⟩

theorem null_traces : Compensation.Window.NullTraces (L.equation hi hf) :=
  fun _ hu _ ht => L.gap_limit hu hf ht

variable {r : ℝ} (W : Compensation.Window D.T r a)

def localWeight (F : ∀ n, Step D P μ n) (W : Compensation.Window D.T r a) (z : Site) :=
  (W.time z.1*W.space z.2)^2 * (price F z*v D z)

include hi hf in
theorem cancellation :
    Tendsto (fun n => ∫ z, localWeight F W z*L.fluctuation f n z ∂base D P μ)
      atTop (𝓝 0) := by
  refine (W.cancellation (L.control hi hf W.pos) (L.null_traces hi hf)).congr fun n => ?_
  rw [((F 0).transfer _).2,Sequence.base_plane]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [equation,weight,diffusion,centered,localWeight,fluctuation,price]
  ring

theorem localWeight_meas (F : ∀ n, Step D P μ n) : Measurable (localWeight F W) :=
  (((W.ht.1.continuous.measurable.comp measurable_fst).mul
    (W.hx.1.continuous.measurable.comp measurable_snd)).pow_const _).mul
    ((F 0).F.q.measurable.mul (Projection.v_meas D))

theorem localWeight_int (F : ∀ n, Step D P μ n) : Integrable (localWeight F W) (base D P μ) := by
  obtain ⟨A,hA,hB⟩ := price_estimate F W.pos
  obtain ⟨B,hC⟩ := W.ht.bound
  obtain ⟨C,hD⟩ := W.hx.bound
  have hb := (norm_nonneg _).trans (hC 0)
  have hc := (norm_nonneg _).trans (hD 0)
  refine Integrable.of_bound (localWeight_meas W F).aestronglyMeasurable
    ((B*C)^2*(A*|D.H.hi/2|)) ?_
  filter_upwards [Step.dates] with z hz
  by_cases ht : z.1 ∈ tsupport W.time
  · rw [localWeight,norm_mul,norm_pow,norm_mul,norm_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hC _) (hD _) (norm_nonneg _) hb) 2)
      (mul_le_mul (hB z hz (W.st ht).1.le)
        ((Projection.v_bound D (Ioc_subset_Icc_self hz)).trans (le_abs_self _))
        (norm_nonneg _) hA.le) (by positivity) (sq_nonneg _)
  · simp only [localWeight,image_eq_zero_of_notMem_tsupport ht,zero_mul,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,norm_zero]
    positivity

include hi hf in
theorem equation_forty_one :
    (∫ z, localWeight F W z*L.covariance f z ∂base D P μ) = 0 :=
  tendsto_nhds_unique (L.weighted_covariance hi hf (localWeight_int W F)) (L.cancellation hi hf W)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
