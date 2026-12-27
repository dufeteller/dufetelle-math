/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityLaw
import LSV.Calibration.V5.Smoothing

/-!
# Mollification with a fixed radius preserves convergence of the joint laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point smoothLaw smoothLaw_mass smoothLaw_tendsto slice_convergence)
open scoped Convolution

def smoothed (k n : ℕ) := spatialMollification k ((D.model P).extended (F.density n))

theorem smoothed_law (k n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 D.T) (z : ℝ × ℝ) :
    F.smoothed k n (t,z) = smoothLaw k (F.law n t) z := by
  change lsvMollify k (fun y => (D.model P).extended (F.density n) (t,y)) z = _
  rw [lsvMollify_eq_right,convolution_def,smoothLaw,F.slice_law n ht,Model.sliceLaw,
    integral_withDensity_ofReal _ _ (Model.slice_measurable (F.measurable n) t).aemeasurable
      (ae_of_all _ fun _ => F.nonnegative _ _)]
  exact (D.model P).extended_average (F.density n) t (fun y => lsvKernel k (z-y))

theorem density_off (n : ℕ) {t : ℝ} (ht : t ∉ Ioc 0 D.T) (w : ℝ × ℝ) :
    Model.slice (F.density n) t w = 0 := by
  unfold Model.slice density
  simp [ht]

theorem smoothed_bound (k n : ℕ) (t : ℝ) : (∫ z, F.smoothed k n (t,z)) ≤ 1 := by
  by_cases ht : t ∈ Ioc 0 D.T
  · simp_rw [F.smoothed_law k n ht]
    exact (smoothLaw_mass k _).2.le
  have he (z : ℝ × ℝ) : (D.model P).extended (F.density n) (t,z) = 0 := by
    by_cases hz : z ∈ (D.model P).band <;>
      simp [Model.extended,hz,F.density_off n ht]
  simp [smoothed,spatialMollification,lsvMollify_eq_right,convolution_def,he]

theorem smoothed_limit {σ : ℕ → ℕ} {u : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ t,
      Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (u t))) (k : ℕ) :
    ∃ g : Point → ℝ, Integrable g (D.model P).ambient ∧
      Tendsto (fun n => ∫ z, |F.smoothed k (σ n) z - g z| ∂(D.model P).ambient) atTop (𝓝 0) := by
  have hm (n : ℕ) := (D.model P).extended_measurable (F.measurable (σ n))
  have hi (n : ℕ) := (D.model P).extended_integrable (F.integrable_density (σ n))
  refine slice_convergence (D.model P) (fun n => F.smoothed k (σ n))
    (fun n => spatialMollification_measurable k _ (hm n))
    (fun n => spatialMollification_integrable (D.model P).clock k _ (hm n) (hi n))
    (fun n z => lsvMollify_nonneg k _ (ae_of_all _ fun _ =>
      (D.model P).extended_nonnegative (F.nonnegative (σ n)) _) z.2)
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
  (∫ z, |F.smoothed k n z - (D.model P).extended (F.density n) z| ∂(D.model P).ambient) ≤ ε

theorem extended_mass (n : ℕ) (t : ℝ) :
    (∫ z, (D.model P).extended (F.density n) (t,z)) ≤ 1 := by
  have he := (D.model P).extended_average (F.density n) t (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  by_cases ht : t ∈ Ioc 0 D.T
  · exact (F.joint_slice n ht).2.le
  simp_rw [F.density_off n ht]
  simp

theorem smoothing_error (k n : ℕ) {t : ℝ}
    (hp : Integrable (fun z => (D.model P).extended (F.density n) (t,z)) volume) :
    (∫ z, |F.smoothed k n (t,z) - (D.model P).extended (F.density n) (t,z)|) ≤ 2 := by
  let f (z : ℝ × ℝ) := (D.model P).extended (F.density n) (t,z)
  have hi := lsvMollify_integrable k f hp
  have h₀ (z : ℝ × ℝ) : 0 ≤ f z := (D.model P).extended_nonnegative (F.nonnegative n) _
  have hs := lsvMollify_nonneg k f (ae_of_all _ h₀)
  refine (integral_mono (hi.sub hp).abs (hi.fun_add hp) (fun z => ?_)).trans ?_
  · exact abs_sub_le_iff.mpr ⟨by linarith [h₀ z],by linarith [hs z]⟩
  rw [integral_add hi hp,lsvMollify_mass k _ hp]
  exact (add_le_add (F.extended_mass n t) (F.extended_mass n t)).trans_eq (by norm_num)

end Sequence

end
end LSV.Calibration.CIR
