/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Clock
import LSV.ContinuousDensityProbability

/-!
# Substitution for Borel rates and for arbitrary pathwise integrals

The speed is strictly positive and the order isomorphism is a
measurable embedding. Hence the rate identities hold with precisely
the same integrability requirements on the two clocks.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Clock
noncomputable section

variable (c : Clock)

def rate (f : ℝ → ℝ) (s : ℝ) := f (c.change.symm s) / c.speed (c.change.symm s)

theorem speed_cancel (f : ℝ → ℝ) (t : ℝ) :
    c.speed t * c.rate f (c.change t) = f t := by
  rw [rate,c.change.symm_apply_apply,mul_div_cancel₀ _ (c.speed_pos t).ne']

theorem embedding : MeasurableEmbedding c.change :=
  c.change.toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem on_set {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving c.change
      ((volume.restrict (c.change ⁻¹' s)).withDensity (fun t => ENNReal.ofReal (c.speed t)))
      (volume.restrict s) := by
  rw [← restrict_withDensity (c.change.continuous.measurable hs)]
  exact c.push.restrict_preimage hs

theorem substitution {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ t in s, c.rate f t) = ∫ t in c.change ⁻¹' s, f t := by
  rw [← (c.on_set hs).integral_comp c.embedding,
    integral_withDensity_ofReal _ _ c.speed_measurable.aemeasurable
      (ae_of_all _ fun t => (c.speed_pos t).le)]
  exact integral_congr_ae (ae_of_all _ (c.speed_cancel f))

theorem integrable_rate {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    IntegrableOn (c.rate f) s ↔ IntegrableOn f (c.change ⁻¹' s) := by
  unfold IntegrableOn
  rw [← (c.on_set hs).integrable_comp_emb c.embedding,
    integrable_withDensity_iff_integrable_smul₀' c.speed_measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (t : ℝ) : (ENNReal.ofReal (c.speed t)).toReal • (c.rate f ∘ c.change) t = f t := by
    rw [ENNReal.toReal_ofReal (c.speed_pos _).le,smul_eq_mul,Function.comp_apply,c.speed_cancel]
  simp only [he]

theorem interval_integral (t : ℝ) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 (c.change t), c.rate f s) = ∫ s in Ioc 0 t, f s := by
  rw [c.substitution measurableSet_Ioc,c.change.preimage_Ioc,c.inverse_zero,
    c.change.symm_apply_apply]

theorem horizon_integrable (T : ℝ) (f : ℝ → ℝ) :
    IntegrableOn (c.rate f) (Icc 0 (c.change T)) ↔ IntegrableOn f (Icc 0 T) := by
  rw [c.integrable_rate measurableSet_Icc,c.change.preimage_Icc,c.inverse_zero,
    c.change.symm_apply_apply]

theorem transfer_ae {T : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), p t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 (c.change T)), p (c.change.symm s) := by
  have hh := c.on_set (measurableSet_Icc (a := 0) (b := c.change T))
  rw [c.change.preimage_Icc,c.inverse_zero,c.change.symm_apply_apply] at hh
  rw [← hh.map_eq]
  apply c.embedding.ae_map_iff.mpr
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h] with t ht
  simpa only [c.change.symm_apply_apply] using ht

end
end LSV.Interval.Clock
