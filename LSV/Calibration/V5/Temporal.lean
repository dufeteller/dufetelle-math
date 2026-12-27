/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.TimePartition

/-!
# Entropy and the time derivative of the scaled log-partition
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Band
variable (W : Band P ι)

def temporal (w : Parameter ι) :=
  2 * W.time w.1 * log (W.Z w) +
    (W.time w.1)^2 * (W.partitionRate w / W.Z w)

theorem temporal_continuous : Continuous W.temporal := by
  have ht := W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))
  have hz (w : Parameter ι) := (W.Z_pos w).ne'
  exact ((continuous_const.mul ht).mul (W.partition_continuous.log hz)).add
    ((ht.pow 2).mul (W.partitionRate_continuous.div W.partition_continuous hz))


theorem temporal_formula (w : Parameter ι) :
    W.temporal w = -(W.family w.1).timePart w.2.1 w.2.2 := by
  let z := (W.family w.1).input w.2.1 w.2.2
  let A := W.family w.1
  let μ := A.law z
  have he (y : ℝ) : log (A.density z y) = W.E w y - log (W.Z w) := by
    change log (exp (W.E w y) / W.Z w) = _
    rw [log_div (exp_pos _).ne' (W.Z_pos _).ne',log_exp]
  have hi : Integrable (W.E w) μ := by
    have hl := A.integrable_grade W.large (z := z) (A.grade_log z) (by decide)
    refine (hl.fun_add (integrable_const (log (W.Z w)))).congr (ae_of_all _ fun y => ?_)
    exact (congrArg (· + log (W.Z w)) (he y)).trans (sub_add_cancel _ _)
  have hs : (∫ y, log (A.density z y) ∂μ) = (∫ y, W.E w y ∂μ) - log (W.Z w) := by
    simp_rw [he]
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hr : W.partitionRate w / W.Z w = ∫ y, W.tiltRate w y ∂μ := by
    unfold μ
    rw [partitionRate,← integral_div,A.law_average]
    exact integral_congr_ae (ae_of_all _ fun _ => (div_mul_eq_mul_div _ _ _).symm)
  have hg : (∫ y, W.tiltRate w y ∂μ) =
      ((-W.A.L) * (∫ y, P.Ut (W.time w.1,y) ∂μ) -
        2 * W.time w.1 * (∫ y, W.E w y ∂μ)) / (W.time w.1)^2 := by
    have hi' := A.integrable_grade W.large (z := z)
      (Grade.fields P (W.time_domain w.1)).2.2.1 (by decide)
    unfold tiltRate
    rw [integral_div,integral_sub (hi'.const_mul _) (hi.const_mul _),
      integral_const_mul,integral_const_mul]
  change 2 * W.time w.1 * log (W.Z w) + (W.time w.1)^2 * (W.partitionRate w / W.Z w) =
    -(2 * W.time w.1 * (∫ y, log (A.density z y) ∂μ) +
      W.A.L * (∫ y, P.Ut (W.time w.1,y) ∂μ))
  rw [hr,hg,hs,mul_div_cancel₀ _ (pow_pos (W.time_pos w.1) 2).ne']
  ring

theorem psi_derivative (v : ι → ℝ) (x : ℝ) {s : ℝ} (hs : s ∈ Ioo W.τ d.T) :
    HasDerivAt (fun r => (W.family r).psi v x) (W.temporal (s,v,x)) s := by
  have hw : s ∈ Icc W.τ d.T := ⟨hs.1.le,hs.2.le⟩
  have hd : HasDerivAt (fun r => (W.time r)^2) (2 * W.time s) s := by
    rw [W.time_eq hw]
    have h : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
      simpa using! (hasDerivAt_id' s).pow 2
    exact h.congr_of_eventuallyEq (by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      rw [W.time_eq hr])
  exact hd.mul ((W.partition_derivative v x hs).log (W.Z_pos (s,v,x)).ne')

theorem psi_increment (v : ι → ℝ) (x : ℝ) {s t : ℝ}
    (hs : s ∈ Icc W.τ d.T) (ht : t ∈ Icc W.τ d.T) (hst : s ≤ t) :
    (W.family t).psi v x - (W.family s).psi v x = ∫ r in Ioc s t, W.temporal (r,v,x) := by
  have hz : Continuous (fun r => W.Z (r,v,x)) :=
    W.partition_continuous.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (fun r => (W.family r).psi v x) :=
    (W.time_continuous.pow 2).mul (hz.log fun r => (W.Z_pos (r,v,x)).ne')
  have hc : Continuous (fun r => W.temporal (r,v,x)) :=
    W.temporal_continuous.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_of_le hst]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hp.continuousOn
    (fun r hr => W.psi_derivative v x ⟨hs.1.trans_lt hr.1,hr.2.trans_le ht.2⟩)
    (hc.intervalIntegrable s t)).symm

end Band
end
end LSV.Calibration.V5
