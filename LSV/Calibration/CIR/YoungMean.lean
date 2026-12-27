/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungConvergence

/-!
# The limiting conditional mean and its integrability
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

variable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))


def M (z : Site) := (L.point hi z).mean
theorem M_meas : Measurable (L.M hi) :=
  Sample.mean_continuous.measurable.comp (L.point_meas hi)

theorem M_pos (z : Site) : 0 < L.M hi z := (L.point_valid hi z).bias.positive

theorem M_int : Integrable (L.M hi) (base D P μ) := by
  have hh := L.integrable hi
  rw [← L.barycentre_eq] at hh
  exact hh.integral_compProd.congr ((L.point_ae hi).mono fun _ hz => hz.2.2.1.symm)

theorem M_subseq {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᵐ z ∂base D P μ,
      Tendsto (fun i => (F (L.σ (σ (τ i)))).M z) atTop (𝓝 (L.M hi z)) := by
  obtain ⟨τ,hτ,ht⟩ := L.subsequence hi hσ
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ht,ae_all_iff.mpr (fun n => (F n).graph_ae)] with z hz he
  exact (Sample.mean_continuous.continuousAt.tendsto.comp hz).congr fun i => (he _).2

def meanDiff (n : ℕ) (z : Site) := |(F (L.σ n)).M z - L.M hi z|

theorem diff_int (n : ℕ) : Integrable (L.meanDiff hi n) (base D P μ) :=
  ((F _).mean_int.sub (L.M_int hi)).abs

def limited (r : ℝ) (n : ℕ) (z : Site) := min (L.meanDiff hi n z) (r+L.M hi z)

theorem limited_meas (r : ℝ) (n : ℕ) : Measurable (L.limited hi r n) :=
  (continuous_abs.measurable.comp ((F (L.σ n)).M_meas.sub (L.M_meas hi))).min (measurable_const.add (L.M_meas hi))

theorem limited_bound (hr : 0 ≤ r) (n : ℕ) (z : Site) :
    ‖L.limited hi r n z‖ ≤ r+L.M hi z := by
  have hn := add_nonneg hr (L.M_pos hi z).le
  rw [limited,meanDiff,Real.norm_of_nonneg (le_min (abs_nonneg _) hn)]
  exact min_le_right _ _

theorem limited_limit (hr : 0 ≤ r) :
    Tendsto (fun n => ∫ z, L.limited hi r n z ∂base D P μ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ,_,ht⟩ := L.M_subseq hi hσ
  refine ⟨τ,?_⟩
  have he : (0:ℝ) = ∫ _ : Site, (0:ℝ) ∂base D P μ := by simp
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun z => r+L.M hi z)
    (fun _ => (L.limited_meas hi r _).aestronglyMeasurable)
    ((integrable_const _).fun_add (L.M_int hi))
    (fun _ => ae_of_all _ (L.limited_bound hi hr _)) ?_
  filter_upwards [ht] with z hz
  simpa only [sub_self,abs_zero,min_eq_left (add_nonneg hr (L.M_pos hi z).le)] using!
    (((hz.sub_const (L.M hi z)).abs).min (tendsto_const_nhds (x := r+L.M hi z)))

end Young

end FirstMoment

end
end LSV.Calibration.CIR
