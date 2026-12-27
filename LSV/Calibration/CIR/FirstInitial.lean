/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstPrice
import LSV.Calibration.CIR.WeakEnergy

/-!
# Truncating only the initial CIR coordinate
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


def cap (n : ℕ) (z : ℝ × ℝ) := (z.1,min z.2 (n:ℝ))

theorem cap_meas (n : ℕ) : Measurable (cap n) :=
  measurable_fst.prodMk (measurable_snd.min measurable_const)

def initial (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) := μ.map (cap n)

theorem initial_map (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    (initial μ n : Measure (ℝ × ℝ)) = (μ : Measure (ℝ × ℝ)).map (cap n) := by
  rw [initial,ProbabilityMeasure.toMeasure_map]

theorem initial_price (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    (initial μ n).map Prod.fst = μ.map Prod.fst := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,initial_map,Measure.map_map measurable_fst (cap_meas n),
    ProbabilityMeasure.toMeasure_map]
  rfl

theorem initial_limit (μ : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (initial μ) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [initial_map,integral_map (cap_meas _).aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (cap_meas n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _) ?_
  refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.2)] with n hn
  simp [cap,min_eq_left hn]

theorem initial_asset (n : ℕ) (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    Integrable (fun z => exp z.1) (initial μ n : Measure (ℝ × ℝ)) := by
  rw [initial_map,integrable_map_measure (by fun_prop) (cap_meas n).aemeasurable]
  exact hx

theorem initial_support (n : ℕ) (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) :
    ∀ᵐ w ∂(initial μ n : Measure (ℝ × ℝ)), w.2 ∈ Icc 0 (n:ℝ) := by
  rw [initial_map,ae_map_iff (cap_meas n).aemeasurable (by measurability)]
  exact hy.mono fun _ h => ⟨le_min h (by positivity),min_le_right ..⟩

theorem initial_high (n : ℕ) (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) (hb : 0 ≤ b) :
    Integrable (fun z => z.2^b) (initial μ n : Measure (ℝ × ℝ)) := by
  refine (integrable_const ((n:ℝ)^b)).mono' (by fun_prop) ?_
  filter_upwards [initial_support n hy] with z h
  rw [Real.norm_of_nonneg (rpow_nonneg h.1 _)]
  exact rpow_le_rpow h.1 h.2 hb


end FirstMoment

end
end LSV.Calibration.CIR
