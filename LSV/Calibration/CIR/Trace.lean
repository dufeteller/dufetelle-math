/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TraceProjection
import LSV.Calibration.CIR.LaplaceTrace

/-!
# Proposition 1. No W¹,¹ zero extension of a joint density for 0 < ν ≤ 1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)

include H

/-- Only the vertical derivative is needed. The joint density may have
arbitrary dependence between price and factor. -/
theorem no_vertical_derivative (hν : ν ≤ 1)
    {p : ℝ × ℝ → ℝ} (hm : Measurable p) (hi : Integrable p plane)
    (hp : ∀ᵐ z ∂plane, 0 ≤ p z)
    (hz : ∀ᵐ z ∂plane, z.2 ≤ 0 → p z = 0)
    (hmarg : (plane.withDensity (fun z => ENNReal.ofReal (p z))).snd = η) :
    ¬ ∃ D, Integrable D plane ∧ VerticalDerivative p D := by
  rintro ⟨D,hd,h⟩
  obtain ⟨F,hF,he,A,hA⟩ := h.representative hi hd
  have hz' : F =ᵐ[volume.restrict (Iic 0)] fun _ => 0 := by
    have hu : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, y ≤ 0 → p (x,y) = 0 :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hz)
    filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae hu,ae_restrict_mem measurableSet_Iic]
      with y h1 h2 h3
    rw [← h1]
    exact integral_eq_zero_of_ae (h2.mono fun _ hk => hk h3)
  have h0 : F 0 = 0 :=
    Measure.eqOn_of_ae_eq hz' hF.continuousOn continuousOn_const (by
      rw [interior_Iic,closure_Iio]) (show (0:ℝ) ∈ Iic 0 by simp)
  apply H.no_zero_trace hν hF h0 hA
  intro s hs
  let G := (Ioi (0:ℝ)).indicator (fun y => exp (-(y*s)))
  have mg : Measurable G := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hb (y : ℝ) : ‖G y‖ ≤ 1 := by
    by_cases hy : y ∈ Ioi (0:ℝ)
    · rw [show G y = exp (-(y*s)) from indicator_of_mem hy _,Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt hy) hs.le))
    simp [G,hy]
  have hg : Integrable (fun z => p z * G z.2) plane :=
    hi.mul_bdd (mg.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hb z.2)
  calc
    laplace η s = ∫ y, G y ∂η :=
      integral_congr_ae (H.positive.mono fun y hy => (indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy) (fun y => exp (-(y*s)))).symm)
    _ = ∫ z, p z * G z.2 ∂plane := by
      rw [← hmarg,Measure.snd,integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hp] with z hz
      rw [ENNReal.toReal_ofReal hz,smul_eq_mul]
    _ = ∫ y, F y * G y := by
      rw [integral_prod_symm _ hg]
      apply integral_congr_ae
      filter_upwards [he] with y hy
      rw [integral_mul_const,← hy]
      rfl
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by by_cases hy : 0 < y <;> simp [G,hy]

end Transition

end
end LSV.Calibration.CIR
