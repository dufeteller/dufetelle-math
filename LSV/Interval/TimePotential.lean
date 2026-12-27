/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.TimePartition
import LSV.Interval.DualEnergy

/-!
# Temporal derivative of the scaled log-partition

The rate splits exactly into conditional entropy and the expected time
derivative of the potential. All fibre expectations are genuine integrals.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

theorem Fibre.integrable_Ut (f : Fibre P) :
    Integrable (fun y => P.Ut (f.t,y)) f.law := by
  obtain ⟨A,_,h⟩ := P.envelope _ (half_pos f.ha)
  apply (integrable_tilted_iff f.integrable_exp _).mpr
  have hm : Measurable (fun y => P.Ut (f.t,y)) := P.mt.comp (measurable_const.prodMk measurable_id)
  apply (f.integrable_extra.const_mul A).mono'
    (f.measurable_exponent.exp.mul hm).aestronglyMeasurable
  filter_upwards [d.ae_factor] with y hy
  change ‖exp (f.exponent y) * P.Ut (f.t,y)‖ ≤ A * (exp (f.exponent y) * exp (f.a / 2 * P.U (f.t,y)))
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs,mul_left_comm A]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [h _ f.ht _ hy,P.R_pos f.ht hy,abs_nonneg (P.Uy (f.t,y)),abs_nonneg (P.Uyy (f.t,y))]

namespace Window
variable (W : Window P ι)

def temporal (w : Parameter ι) :=
  2 * W.time w.1 * log (W.atParam w).Z +
    (W.time w.1)^2 * (W.partitionRate w / (W.atParam w).Z)

theorem temporal_continuous : Continuous W.temporal := by
  have ht := W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))
  have hz (w : Parameter ι) := (W.atParam w).Z_pos.ne'
  exact ((continuous_const.mul ht).mul (W.partition_continuous.log hz)).add
    ((ht.pow 2).mul (W.partitionRate_continuous.div W.partition_continuous hz))

theorem temporal_formula (w : Parameter ι) :
    W.temporal w = -2 * W.time w.1 * (W.atParam w).entropy -
      W.L * ∫ y, P.Ut (W.time w.1,y) ∂(W.atParam w).law := by
  let f := W.atParam w
  have hi : Integrable f.exponent f.law :=
    f.integrable_z.sub (f.integrable_U.const_mul _)
  have he : f.entropy = (∫ y, f.exponent y ∂f.law) - log f.Z := by
    simp_rw [Fibre.entropy,f.log_u]
    change (∫ y, f.exponent y - log f.Z ∂f.law) = _
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hr : W.partitionRate w / f.Z = ∫ y, W.tiltRate w y ∂f.law := by
    rw [partitionRate,← integral_div,f.average]
    exact integral_congr_ae (ae_of_all _ fun _ => (div_mul_eq_mul_div _ _ _).symm)
  have hg : (∫ y, W.tiltRate w y ∂f.law) =
      ((-W.L) * (∫ y, P.Ut (W.time w.1,y) ∂f.law) -
        2 * W.time w.1 * (∫ y, f.exponent y ∂f.law)) / (W.time w.1)^2 := by
    unfold tiltRate
    rw [integral_div]
    refine congrArg (· / (W.time w.1)^2) ?_
    have hi' : Integrable (fun y => -W.L * P.Ut (W.time w.1,y)) f.law :=
      f.integrable_Ut.const_mul _
    change (∫ y, -W.L * P.Ut (W.time w.1,y) - 2*W.time w.1 * f.exponent y ∂f.law) = _
    rw [integral_sub hi' (hi.const_mul _),integral_const_mul,integral_const_mul]
  change 2 * W.time w.1 * log f.Z + (W.time w.1)^2 * (W.partitionRate w / f.Z) =
    -2 * W.time w.1 * f.entropy - W.L * ∫ y, P.Ut (W.time w.1,y) ∂f.law
  rw [hr,hg,he,mul_div_cancel₀ _ (pow_pos (W.time_pos w.1) 2).ne']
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
  exact hd.mul ((W.partition_derivative v x hs).log (W.atParam (s,v,x)).Z_pos.ne')

theorem psi_increment (v : ι → ℝ) (x : ℝ) {s t : ℝ}
    (hs : s ∈ Icc W.τ d.T) (ht : t ∈ Icc W.τ d.T) (hst : s ≤ t) :
    (W.family t).psi v x - (W.family s).psi v x = ∫ r in Ioc s t, W.temporal (r,v,x) := by
  have hz : Continuous (fun r => (W.atParam (r,v,x)).Z) :=
    W.partition_continuous.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (fun r => (W.family r).psi v x) :=
    (W.time_continuous.pow 2).mul (hz.log fun r => (W.atParam (r,v,x)).Z_pos.ne')
  have hc : Continuous (fun r => W.temporal (r,v,x)) :=
    W.temporal_continuous.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_of_le hst]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hp.continuousOn
    (fun r hr => W.psi_derivative v x ⟨hs.1.trans_lt hr.1,hr.2.trans_le ht.2⟩)
    (hc.intervalIntegrable s t)).symm

end Window
end
end LSV.Interval
