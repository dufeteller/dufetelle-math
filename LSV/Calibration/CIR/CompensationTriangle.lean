/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionLimit

/-!
# Symmetric time pairing of a localized scalar equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

abbrev Site := ℝ × ℝ
variable {T R t x y : ℝ}


abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
abbrev space (R : ℝ) := (volume : Measure ℝ).restrict (Icc (-R) R)
abbrev box (T R : ℝ) := (times T).prod (space R)

def past (t : ℝ) := {w : Site | w.1 ≤ t}
def triangle := {p : Site × Site | p.2.1 ≤ p.1.1}

theorem distinct_dates : ∀ᵐ p ∂(box T R).prod (box T R), p.1.1 ≠ p.2.1 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  refine ae_of_all _ fun z => ?_
  exact Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂times T, z.1 ≠ t by
      rw [ae_iff]
      simpa only [not_not,eq_comm (a := z.1),ofPred_eq_eq_singleton] using
        measure_singleton (μ := times T) z.1)

theorem half_pairing (k : Site → Site → ℝ)
    (hi : Integrable (Function.uncurry k) ((box T R).prod (box T R)))
    (hs : ∀ z w, k z w = k w z)
    (hz : ∀ᵐ z ∂box T R, (∫ w, k z w ∂box T R) = 0) :
    (∫ z, ∫ w in past z.1, k z w ∂box T R ∂box T R) = 0 := by
  let β := box T R
  let K := Function.uncurry k
  let g := triangle.indicator K
  have hm : MeasurableSet triangle := measurableSet_le
    (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  have hg : Integrable g (β.prod β) := hi.indicator hm
  have hf : (∫ p, K p ∂β.prod β) = 0 := by
    rw [integral_prod K hi]
    exact integral_eq_zero_of_ae hz
  have he : K =ᵐ[β.prod β] (fun p => g p + (g ∘ Prod.swap) p) := by
    filter_upwards [distinct_dates] with p hp
    rcases hp.lt_or_gt with h|h
    · simp [g,triangle,h.le,not_le.mpr h,K]
      exact hs _ _
    simp [g,triangle,h.le,not_le.mpr h,K]
  have hs' := hg.swap
  rw [integral_congr_ae he,integral_add hg hs',
    show (∫ p, (g ∘ Prod.swap) p ∂β.prod β) = ∫ p, g p ∂β.prod β from by
      change (∫ p, g (Prod.swap p) ∂β.prod β) = _
      rw [← integral_map measurable_swap.aemeasurable (show AEStronglyMeasurable g
        ((β.prod β).map Prod.swap) by rw [Measure.prod_swap]; exact hg.1),Measure.prod_swap]] at hf
  have ht : (∫ p, g p ∂β.prod β) = 0 := by linarith
  rw [integral_prod g hg] at ht
  refine Eq.trans ?_ ht
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_indicator (show MeasurableSet (past z.1) from measurable_fst measurableSet_Iic)]
  rfl

end Compensation

end
end LSV.Calibration.CIR
