/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorBudget

/-!
# Restricting the clock and transporting weighted integral bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Chain (area spanTime)
namespace InteriorFlow
variable {F G : Field} {T c d K x t r : ℝ} {m n : ℕ}

open scoped Convolution
open ContinuousLinearMap (lsmul)
variable {z : ℝ × ℝ} {N : ℕ} {f g : Field}


open LogApprox (clock)
open CIR.Dynamic (Budget)
variable {I : Set ℝ}

theorem restricted_plane (T : ℝ) (m : ℕ) (I : Set ℝ) :
    LogApprox.plane ((clock T m).restrict I) = ((Fisher.plane T).restrict (slab I)).withDensity
      (fun z => ENNReal.ofReal (z.1^m)) := by
  have he : slab I = I ×ˢ (univ : Set ℝ) := by ext; simp [slab]
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t^m)) :=
    (measurable_id.pow_const m).ennreal_ofReal
  unfold LogApprox.plane clock
  simp only [Real.rpow_natCast]
  rw [he,Fisher.plane,← Measure.restrict_prod_eq_prod_univ,restrict_withDensity',
    prod_withDensity_left hm]
  rfl

theorem plane_le (T : ℝ) : Fisher.plane T ≤ volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

theorem clock_budget (hi : Budget volume f K) (hp : ∀ z, 0 ≤ f z)
    (hg : Measurable g) (hI : MeasurableSet I)
    (h : ∀ z ∈ slab I, |z.1^m*g z| ≤ f z) (T : ℝ) :
    Budget (LogApprox.plane ((clock T m).restrict I)) g K := by
  let μ := (Fisher.plane T).restrict (slab I)
  have hl : μ ≤ volume := Measure.restrict_le_self.trans (plane_le T)
  have hb : Budget μ f K :=
    ⟨hi.integrable.mono_measure hl,(integral_mono_measure hl (ae_of_all _ hp) hi.integrable).trans hi.upper⟩
  have hm := (measurable_fst.pow_const m).aemeasurable (μ := μ)
  have hn := (ae_restrict_of_ae (s := slab I) (Fisher.dates T)).mono fun z hz => pow_nonneg hz.1.le m
  have hh : ∀ᵐ z ∂μ, |z.1^m*g z| ≤ f z :=
    (ae_restrict_mem (measurable_fst hI)).mono h
  obtain ⟨ha,hb'⟩ := hb.dominate (hm.mul hg.aemeasurable).aestronglyMeasurable hh
  rw [restricted_plane]
  refine ⟨?_,?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply ha.congr
    filter_upwards [hn] with z hz
    simp only [Pi.mul_apply,smul_eq_mul,ENNReal.toReal_ofReal hz]
  rw [integral_withDensity_ofReal _ _ hm hn]
  exact (le_abs_self _).trans hb'

end InteriorFlow

end
end LSV.Calibration.CIR
