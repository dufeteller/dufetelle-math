/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftBand

/-!
# The integral over a price segment inherits the translated bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band scoreCost measurable_scoreCost)
open Flux (radius radius_pos radius_le)
namespace Morrey

variable {T p R d s B M L τ e x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z : Pt} {a f g J : Field} {n : ℕ}


def segment (x : ℝ) (f : Field) (z : Pt) :=
  ∫ u in Ioc (0:ℝ) 1, translateX (x*u) f z

theorem segment_meas (hf : Measurable f) (x : ℝ) : Measurable (segment x f) := by
  have hm : Measurable (fun w : Pt × ℝ => translateX (x*w.2) f w.1) :=
    hf.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.add (measurable_const.mul measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem segment_bound (hp : 1 < p) (hq : 0 < g z) (hf : Measurable f) (x : ℝ) :
    scoreCost p g (segment x f) z ≤
      ∫⁻ u in Ioc (0:ℝ) 1, scoreCost p g (translateX (x*u) f) z := by
  have he : (∫ _ in Ioc (0:ℝ) 1, g z) = g z := by simp
  have hm : Measurable (fun u => translateX (x*u) f z) :=
    hf.comp (measurable_const.prodMk (measurable_const.add (measurable_const.mul measurable_id)))
  have hh := V5.mixture_holder (μ := volume.restrict (Ioc (0:ℝ) 1))
    (q := fun _ => g z) hp measurable_const (fun _ => hq) (integrable_const _)
      (by rwa [he]) hm
  rw [he] at hh
  exact hh

theorem region_dates (τ : ℝ) : ∀ᵐ z ∂region τ, z.1 ∈ Ioc τ (2*τ) :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem segment_band (hp : 1 < p) (hτ : 0 < τ) (hT : 2*τ ≤ T) (hf : Measurable f)
    {A : ℝ≥0∞}
    (hi : ∀ u ∈ Ioc (0:ℝ) 1, bandCost τ p q.q (translateX (x*u) f) ≤ A) :
    bandCost τ p q.q (segment x f) ≤ A := by
  let : SFinite (region τ) := by unfold region; infer_instance
  let G (z : Pt) (u : ℝ) := scoreCost p q.q (translateX (x*u) f) z
  have hm : Measurable (Function.uncurry G) := by
    have hh : Measurable (fun w : Pt × ℝ => translateX (x*w.2) f w.1) :=
      hf.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.add (measurable_const.mul measurable_snd)))
    exact (((continuous_abs.measurable.comp hh).pow_const p).div
      ((q.measurable.comp measurable_fst).pow_const (p-1))).ennreal_ofReal
  rw [cost_region _ _ q.measurable (segment_meas hf _)]
  have he : (∫⁻ z, ∫⁻ u in Ioc (0:ℝ) 1, G z u ∂volume ∂region τ) ≤ A := by
    rw [lintegral_lintegral_swap (f := G) hm.aemeasurable]
    apply le_trans _ (le_of_eq (show (∫⁻ _ in Ioc (0:ℝ) 1, A) = A by simp))
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (cost_region τ p q.measurable (translate_meas hf (x*u))).symm.trans_le (hi u hu)
  refine le_trans (lintegral_mono_ae ?_) he
  filter_upwards [region_dates τ] with z hz
  exact segment_bound hp (z := z) (g := q.q)
    (q.positive _ ⟨hτ.trans hz.1,hz.2.trans hT⟩ _) hf _

end Morrey

end
end LSV.Calibration.CIR
