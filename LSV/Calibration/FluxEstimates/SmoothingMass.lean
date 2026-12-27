/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.SmoothingAssembly
import LSV.Calibration.FluxEstimates.KernelDensity

open MeasureTheory Set Filter

namespace LSV.FluxEstimates

noncomputable section

/-- Smoothing only in the price coordinate, expressed using a law of shifts. -/
def smoothPriceBy (k : Measure ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  ∫ z, p (w.1,(w.2.1-z,w.2.2)) ∂k

theorem smoothPriceBy_measurable (k : Measure ℝ) [SFinite k]
    (p : ℝ × (ℝ × ℝ) → ℝ) (hp : Measurable p) : Measurable (smoothPriceBy k p) := by
  have hm : Measurable (fun u : (ℝ × (ℝ × ℝ)) × ℝ =>
      p (u.1.1,(u.1.2.1-u.2,u.1.2.2))) :=
    hp.comp (measurable_fst.fst.prodMk
      ((measurable_fst.snd.fst.sub measurable_snd).prodMk measurable_fst.snd.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem smoothPriceBy_nonnegative (k : Measure ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (w : ℝ × (ℝ × ℝ)) :
    0 ≤ smoothPriceBy k p w :=
  integral_nonneg (fun z => hp _)

theorem smoothPriceBy_kernel (p : ℝ × (ℝ × ℝ) → ℝ) (K : ℝ → ℝ) (h : ℝ)
    (hh : 0 < h) (hK : Measurable K) (hK0 : ∀ z, 0 ≤ K z)
    (w : ℝ × (ℝ × ℝ)) :
    smoothPriceBy (kernelLaw (dilatedKernel K h)) p w =
      ∫ z, dilatedKernel K h z * p (w.1,(w.2.1-z,w.2.2)) :=
  LSV.integral_withDensity_ofReal volume (dilatedKernel K h)
    (((hK.comp (measurable_id.div_const h)).div_const h).aemeasurable)
    (ae_of_all _ fun z => div_nonneg (hK0 _) hh.le) _

/-- Smoothing preserves the mass of each integrable nonnegative price-factor
slice. Proof by product integrability and translation of Lebesgue measure. -/
theorem smoothPriceBy_time_mass (k : Measure ℝ) [IsProbabilityMeasure k]
    (p : ℝ × (ℝ × ℝ) → ℝ) (t : ℝ)
    (hp : Measurable p) (h0 : ∀ w, 0 ≤ p w)
    (hi : Integrable (fun w : ℝ × ℝ => p (t,w)) (volume.prod volume)) :
    (∫ w : ℝ × ℝ, smoothPriceBy k p (t,w) ∂volume.prod volume) =
      ∫ w : ℝ × ℝ, p (t,w) ∂volume.prod volume := by
  let G := fun u : ℝ × (ℝ × ℝ) => p (t,(u.2.1-u.1,u.2.2))
  let m := ∫ w : ℝ × ℝ, p (t,w) ∂volume.prod volume
  have hg : Measurable G :=
    hp.comp (measurable_const.prodMk
      ((measurable_snd.fst.sub measurable_fst).prodMk measurable_snd.snd))
  have hs (z : ℝ) :
      Integrable (fun w : ℝ × ℝ => G (z,w)) (volume.prod volume) ∧
      (∫ w : ℝ × ℝ, G (z,w) ∂volume.prod volume) = m := by
    let e := (MeasurableEquiv.addRight (-z)).prodCongr (MeasurableEquiv.refl ℝ)
    have he : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_add_right volume (-z)).prod (MeasurePreserving.id volume)
    exact ⟨he.integrable_comp_of_integrable hi, he.integral_comp' (fun w => p (t,w))⟩
  have hG := (LSV.integrable_nonnegative_prod_of_fibre_bound k (volume.prod volume)
    G (fun _ => m) hg.aestronglyMeasurable (ae_of_all _ fun _ => h0 _)
    (integrable_const m) (ae_of_all _ fun z => ⟨(hs z).1, (hs z).2.le⟩)).1
  change (∫ w : ℝ × ℝ, (∫ z, G (z,w) ∂k) ∂volume.prod volume) = m
  rw [← integral_prod_symm _ hG, integral_prod _ hG]
  have hmass := integral_congr_ae (ae_of_all k fun z => (hs z).2)
  rw [hmass, integral_const, probReal_univ, one_smul]

end

end LSV.FluxEstimates
