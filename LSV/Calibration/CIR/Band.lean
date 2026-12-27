/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Deviation
import LSV.Calibration.CIR.Evolution

/-!
# Positive time strips for the CIR entropy and the scalar price generator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

open LSV.Interval (Controlled Parameter)

variable (τ : J.D.Time)

def time (s : ℝ) : ℝ := projIcc τ.val J.D.T τ.2.2 s

omit [Fintype ι] in
theorem time_mem (s : ℝ) : J.time τ s ∈ Icc τ.val J.D.T :=
  (projIcc τ.val J.D.T τ.2.2 s).property

omit [Fintype ι] in
theorem time_eq {s : ℝ} (hs : s ∈ Icc τ.val J.D.T) : J.time τ s = s := by
  rw [time,projIcc_of_mem _ hs]

omit [Fintype ι] in
theorem time_continuous : Continuous (J.time τ) :=
  continuous_subtype_val.comp continuous_projIcc

def date (s : ℝ) : J.D.Time := ⟨J.time τ s,τ.2.1.trans_le (J.time_mem τ s).1,(J.time_mem τ s).2⟩

omit [Fintype ι] in
theorem date_continuous : Continuous (J.date τ) :=
  (J.time_continuous τ).subtype_mk _

def temp (s : ℝ) := J.D.temp J.m (J.date τ s)
def tempRate (s : ℝ) := (J.m : ℝ) * J.time τ s ^ (J.m - 1)
def temporal (w : Parameter ι) := -J.tempRate τ w.1 * J.A.entropy (J.temp τ w.1,w.2)
def spatial (w : Parameter ι) := J.A.difference (J.temp τ w.1) w.2.1 w.2.2

omit [Fintype ι] in
theorem temp_continuous : Continuous (J.temp τ) :=
  (J.D.temp_continuous _).comp (J.date_continuous τ)

theorem temporal_continuous : Continuous (J.temporal τ) :=
  ((continuous_const.mul (((J.time_continuous τ).comp continuous_fst).pow _)).neg).mul
    (J.A.continuous_entropy.comp (((J.temp_continuous τ).comp continuous_fst).prodMk continuous_snd))

theorem spatial_continuous : Continuous (J.spatial τ) :=
  (J.A.continuous_slopeXX.sub J.A.continuous_slopeX).comp
    (((J.temp_continuous τ).comp continuous_fst).prodMk continuous_snd)

theorem control : Controlled (J.temporal τ) ∧ Controlled (J.spatial τ) := by
  have hk := J.A.support_compact
  obtain ⟨M,hM⟩ := hk.bddAbove
  let y := M + 1
  have hy : y ∉ J.A.supportSet := fun h => (show M < y by unfold y; linarith).not_ge (hM h)
  constructor
  · refine ⟨J.temporal_continuous τ,insert y J.A.supportSet,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ J.A.supportSet
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    refine ⟨y,mem_insert _ _,fun t v => ?_⟩
    simp only [temporal,Stage.entropy,Stage.logRatio,J.A.slice_outside _ _ h,J.A.slice_outside _ _ hy]
  · refine ⟨J.spatial_continuous τ,insert y J.A.supportSet,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ J.A.supportSet
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    exact ⟨y,mem_insert _ _,fun t v => (J.A.difference_outside _ _ h).trans
      (J.A.difference_outside _ _ hy).symm⟩

theorem psi_derivative (v : ι → ℝ) (x : ℝ) {s : ℝ} (hs : s ∈ Ioo τ.val J.D.T) :
    HasDerivAt (fun r => (J.A.slice (J.temp τ r,v,x)).psi) (J.temporal τ (s,v,x)) s := by
  have hd : HasDerivAt (J.time τ) 1 s := by
    refine (hasDerivAt_id' s).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    exact J.time_eq τ hr
  have he : HasDerivAt (fun r => (J.temp τ r).val) (J.tempRate τ s) s := by
    simpa only [mul_one] using! hd.pow J.m
  exact J.A.thermal_diff v x (J.temp τ) he

theorem psi_increment (v : ι → ℝ) (x : ℝ) {s t : ℝ}
    (hs : s ∈ Icc τ.val J.D.T) (ht : t ∈ Icc τ.val J.D.T) (hst : s ≤ t) :
    (J.A.slice (J.temp τ t,v,x)).psi - (J.A.slice (J.temp τ s,v,x)).psi =
      ∫ r in Ioc s t, J.temporal τ (r,v,x) := by
  have hp : Continuous (fun r => (J.A.slice (J.temp τ r,v,x)).psi) :=
    J.A.continuous_psi.comp ((J.temp_continuous τ).prodMk continuous_const)
  have hc : Continuous (fun r => J.temporal τ (r,v,x)) :=
    (J.temporal_continuous τ).comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_of_le hst]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hp.continuousOn
    (fun r hr => J.psi_derivative τ v x ⟨hs.1.trans_lt hr.1,hr.2.trans_le ht.2⟩)
    (hc.intervalIntegrable s t)).symm

end Scheme

end
end LSV.Calibration.CIR
