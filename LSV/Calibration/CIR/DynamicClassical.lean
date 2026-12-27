/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicIncrement
import LSV.Calibration.CIR.LogFamily

/-!
# Identification of the weak time score on a smooth reference slab
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 230000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}


theorem current_eq (A : LogApprox.Classical U.F.q D.a) (hz : z ∈ slab (Ioo 0 D.T)) :
    U.F.q.q z * U.J z = 2*current U.F.q D.a z := by
  have ha := A.coefficient.contDiffAt
    ((isOpen_Ioo.preimage (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).mem_nhds hz)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (by positivity : 0 < (n:ℝ)⁻¹).ne'
  have he : (D.data P).ax z = price D.a z :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp (hx ha)).comp hn).limUnder_eq
  have hp : 0 < U.F.q.q z := U.F.q.positive _ (Ioo_subset_Ioc_self hz) _
  dsimp only [J,Score.J]
  rw [he]
  change U.F.q.q z*(price D.a z+D.a z+D.a z*U.F.q.score z) = _
  rw [A.score_id hz,current]
  field_simp

theorem interior_dates : ∀ᵐ z ∂U.law, z ∈ slab (Ioo 0 D.T) := by
  rw [law,U.F.paid_eq]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae (LogApprox.clock_ae _ _))

theorem classical_beta (A : LogApprox.Classical U.F.q D.a) :
    ∀ᵐ z ∂U.law, U.β z = time U.F.q.q z/U.F.q.q z := by
  apply U.F.paid_ac.ae_le
  apply U.F.prices_ac.ae_le
  rw [Sequence.base_plane]
  have hm := U.score.measurable
  have hg : Measurable (fun z => time U.F.q.q z/U.F.q.q z) :=
    (LogApprox.meas_part U.F.q.q (1,0)).div U.F.q.measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm hg)).mpr
  have ht : ∀ᵐ t ∂Fisher.times D.T, t ∈ Ioo 0 D.T := by
    rw [show Fisher.times D.T = volume.restrict (Ioo 0 D.T) from
      Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm)]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht,Score.TimeScore.flux_derivative (D.target P) U.F.q U.F.equation U.score]
    with t ht' hd
  obtain ⟨f,hf,hc,_,he⟩ := hd.line
  have hh (x : ℝ) := (A.equation (t,x) ht').const_mul 2
  have hf' : f = (fun x => 2*current U.F.q D.a (t,x)) := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ hc
      (continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt)
    filter_upwards [hf] with x hx
    exact hx.trans (U.current_eq A ht')
  rw [hf'] at he
  filter_upwards [he] with x hx
  have hp := U.F.q.positive t (Ioo_subset_Ioc_self ht') x
  have he' : U.F.q.q (t,x)*(2*U.β (t,x)) = 2*time U.F.q.q (t,x) := hx.unique (hh x)
  exact (eq_div_iff hp.ne').mpr (by linarith)

end Quadratic.Construction
end
end LSV.Calibration.CIR
