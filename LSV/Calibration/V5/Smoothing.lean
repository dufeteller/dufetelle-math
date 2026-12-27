/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.WeakSlices

/-!
# Smoothing on each spatial plane with a uniform time-integrated error
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)

open LSV.Interval (smoothLaw smoothLaw_mass smoothLaw_tendsto slice_convergence)
open scoped Convolution

def smoothed (k n : ℕ) := spatialMollification k (d.scalarModel.extended (F.density n))

theorem smoothed_law (k n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) (z : ℝ × ℝ) :
    F.smoothed k n (t,z) = smoothLaw k (F.law n t) z := by
  change lsvMollify k (fun y => d.scalarModel.extended (F.density n) (t,y)) z = _
  rw [lsvMollify_eq_right,convolution_def,smoothLaw,F.slice_law n ht,Model.sliceLaw,
    integral_withDensity_ofReal _ _ (Model.slice_measurable (F.measurable n) t).aemeasurable
      (ae_of_all _ fun _ => F.nonnegative _ _)]
  exact d.scalarModel.extended_average (F.density n) t (fun y => lsvKernel k (z-y))

theorem density_off (n : ℕ) {t : ℝ} (ht : t ∉ Ioc 0 d.T) (w : ℝ × ℝ) :
    Model.slice (F.density n) t w = 0 := by
  unfold Model.slice density
  exact indicator_of_notMem (show ((t,w.1),w.2) ∉ {z : Cylinder | z.1.1 ∈ Ioc 0 d.T} from ht) _

theorem smoothed_bound (k n : ℕ) (t : ℝ) : (∫ z, F.smoothed k n (t,z)) ≤ 1 := by
  by_cases ht : t ∈ Ioc 0 d.T
  · simp_rw [F.smoothed_law k n ht]
    exact (smoothLaw_mass k _).2.le
  have he (z : ℝ × ℝ) : d.scalarModel.extended (F.density n) (t,z) = 0 := by
    by_cases hz : z ∈ d.scalarModel.band <;>
      simp [Model.extended,hz,F.density_off n ht]
  simp [smoothed,spatialMollification,lsvMollify_eq_right,convolution_def,he]

theorem smoothed_limit {σ : ℕ → ℕ} {u : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ t,
      Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (u t))) (k : ℕ) :
    ∃ g : Point → ℝ, Integrable g d.scalarModel.ambient ∧
      Tendsto (fun n => ∫ z, |F.smoothed k (σ n) z - g z| ∂d.scalarModel.ambient) atTop (𝓝 0) := by
  have hm (n : ℕ) := d.scalarModel.extended_measurable (F.measurable (σ n))
  have hi (n : ℕ) := d.scalarModel.extended_integrable (F.integrable_density (σ n))
  refine slice_convergence d.scalarModel (fun n => F.smoothed k (σ n))
    (fun n => spatialMollification_measurable k _ (hm n))
    (fun n => spatialMollification_integrable d.scalarModel.clock k _ (hm n) (hi n))
    (fun n z => lsvMollify_nonneg k _ (ae_of_all _ fun _ =>
      d.scalarModel.extended_nonnegative (F.nonnegative (σ n)) _) z.2)
    (fun n => F.smoothed_bound k (σ n)) ?_
  intro t ht
  let ν := u t
  have hν := h t
  refine ⟨smoothLaw k ν,(smoothLaw_mass k ν).1,(smoothLaw_mass k ν).2,fun z => ?_,?_⟩
  · apply (smoothLaw_tendsto k hν z).congr'
    refine Eventually.of_forall fun n => ?_
    exact (F.smoothed_law k (σ n) ht z).symm
  · apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => ?_
    simp_rw [F.smoothed_law k (σ n) (t := t) ht]
    exact (smoothLaw_mass k _).2.symm

def SmoothingBound : Prop := ∀ ε > (0:ℝ), ∃ k : ℕ, ∀ n : ℕ,
  (∫ z, |F.smoothed k n z - d.scalarModel.extended (F.density n) z| ∂d.scalarModel.ambient) ≤ ε

theorem extended_mass (n : ℕ) (t : ℝ) :
    (∫ z, d.scalarModel.extended (F.density n) (t,z)) ≤ 1 := by
  have he := d.scalarModel.extended_average (F.density n) t (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  by_cases ht : t ∈ Ioc 0 d.T
  · exact (F.joint_slice n ht).2.le
  simp_rw [F.density_off n ht]
  simp

theorem smoothing_error (k n : ℕ) {t : ℝ}
    (hp : Integrable (fun z => d.scalarModel.extended (F.density n) (t,z)) volume) :
    (∫ z, |F.smoothed k n (t,z) - d.scalarModel.extended (F.density n) (t,z)|) ≤ 2 := by
  let f (z : ℝ × ℝ) := d.scalarModel.extended (F.density n) (t,z)
  have hi := lsvMollify_integrable k f hp
  have h₀ (z : ℝ × ℝ) : 0 ≤ f z := d.scalarModel.extended_nonnegative (F.nonnegative n) _
  have hs := lsvMollify_nonneg k f (ae_of_all _ h₀)
  refine (integral_mono (hi.sub hp).abs (hi.fun_add hp) (fun z => ?_)).trans ?_
  · exact abs_sub_le_iff.mpr ⟨by linarith [h₀ z],by linarith [hs z]⟩
  rw [integral_add hi hp,lsvMollify_mass k _ hp]
  exact (add_le_add (F.extended_mass n t) (F.extended_mass n t)).trans_eq (by norm_num)

theorem smoothing_of_variation (h : F.variationBound) : F.SmoothingBound := by
  obtain ⟨C,hC⟩ := h
  intro ε hε
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  have htend : Tendsto (fun k : ℕ => 2/((k:ℝ)+1)/δ*C) atTop (𝓝 0) := by
    have hh := ((penalty_tends.const_mul 2).div_const δ).mul_const C
    simpa only [penalty,mul_one_div,mul_zero,zero_div,zero_mul] using hh
  obtain ⟨k,hk⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨k,fun n => ?_⟩
  obtain ⟨G,hi,hb,hg⟩ := hC n
  let c := 2/((k:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  let early := (Icc 0 δ).indicator (fun _ => (2:ℝ))
  have hi' : Integrable early d.scalarModel.clock := (integrable_const _).indicator measurableSet_Icc
  have he : (∫ t, early t ∂d.scalarModel.clock) ≤ 2*δ := by
    unfold early
    rw [integral_indicator measurableSet_Icc,setIntegral_const,
      smul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hle : d.scalarModel.clock (Icc 0 δ) ≤ volume (Icc 0 δ) := Measure.restrict_le_self _
    exact (show d.scalarModel.clock.real (Icc 0 δ) ≤ volume.real (Icc 0 δ) from
      ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne hle).trans_eq
        (by rw [volume_real_Icc,sub_zero,max_eq_left hd.le])
  have hp := d.scalarModel.extended_integrable (F.integrable_density n)
  have hm := spatialMollification_integrable d.scalarModel.clock k _
    (d.scalarModel.extended_measurable (F.measurable n)) hp
  let E (w : Point) := |F.smoothed k n w - d.scalarModel.extended (F.density n) w|
  have hE : Integrable E d.scalarModel.ambient := (hm.sub hp).abs
  change (∫ w, E w ∂d.scalarModel.ambient) ≤ _
  rw [integral_prod E hE]
  refine (integral_mono_ae hE.integral_prod_left (hi'.fun_add (hi.const_mul (c/δ))) ?_).trans ?_
  · filter_upwards [hg,d.scalarModel.ae_clock,hp.prod_right_ae] with t hv ht hpt
    have hn : 0 ≤ ∫ z, E (t,z) := integral_nonneg fun _ => abs_nonneg _
    have hu : t * (∫ z, E (t,z)) ≤ c * G t := hv.approx ht.1.le k
    by_cases h' : t ≤ δ
    · have h₀ : 0 ≤ c/δ * G t := by
        rw [div_mul_eq_mul_div]
        exact div_nonneg ((mul_nonneg ht.1.le hn).trans hu) hd.le
      exact (F.smoothing_error k n hpt).trans
        ((indicator_of_mem (show t ∈ Icc 0 δ from ⟨ht.1.le,h'⟩) (fun _ => (2:ℝ))).symm.le.trans
          (le_add_of_nonneg_right h₀))
    · have hh : early t = 0 := indicator_of_notMem (fun hx => h' hx.2) _
      rw [hh,zero_add,div_mul_eq_mul_div,le_div_iff₀' hd]
      exact (mul_le_mul_of_nonneg_right (le_of_not_ge h') hn).trans hu
  rw [integral_add hi' (hi.const_mul _),integral_const_mul]
  have hu := mul_le_mul_of_nonneg_left hb (div_pos hc hd).le
  change c/δ*C < ε/2 at hk
  linarith [show δ = ε/4 from rfl]

end Sequence
end
end LSV.Calibration.V5
