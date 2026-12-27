/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftTransfer

/-!
# Relative translation bounds on a complete time band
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


theorem shifted_band (hτ : 0 < τ) (hT : 2*τ ≤ T) (hd : 0 < d)
    (hB : 0 < B) (hM : 0 < M) (h : DensityWindow.Admissible (2*p-1) (√τ) d B q.q)
    (hf : Measurable f) (hi : bandCost τ (2*p) q.q f ≤ ENNReal.ofReal (M*τ^(1-2*p/2)))
    (hx : |x| ≤ d*√τ) :
    bandCost τ p q.q (translateX x f) ≤ ENNReal.ofReal ((M+B)*τ^(1-p/2)) := by
  let G := fun t => ENNReal.ofReal (τ^(p/2))*payment q.q f (2*p) t +
    ENNReal.ofReal (τ^(-(p/2)))*ENNReal.ofReal B
  have he : bandCost τ p q.q (translateX x f) ≤ ∫⁻ t in Ioc τ (2*τ), G t := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hu : t ∈ Ioc 0 T := ⟨hτ.trans ht.1,ht.2.trans hT⟩
    have hb : t ∈ band (√τ) := by
      rw [band,sq_sqrt hτ.le]
      exact Ioc_subset_Icc_self ht
    exact transfer_price q hτ hu hf (h.shift (sqrt_pos.mpr hτ) hd hb hu hx)
  have hm : Measurable (payment q.q f (2*p)) :=
    (measurable_scoreCost q.measurable hf).lintegral_prod_right'
  unfold G at he
  erw [lintegral_add_left (measurable_const.mul hm),lintegral_const_mul _ hm,
    setLIntegral_const,Real.volume_Ioc,show 2*τ-τ = τ by ring] at he
  refine he.trans ((add_le_add (mul_le_mul_right hi _) le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [mul_left_comm,← rpow_add hτ,show p/2+(1-2*p/2)=1-p/2 by ring,add_mul]
  congr 1
  rw [mul_comm _ B,mul_assoc,sub_eq_add_neg,Real.rpow_add hτ,Real.rpow_one]
  ring

def region (τ : ℝ) := (volume.restrict (Ioc τ (2*τ))).prod (volume : Measure ℝ)

theorem cost_region (τ p : ℝ) (hq : Measurable g) (hf : Measurable f) :
    bandCost τ p g f = ∫⁻ z, scoreCost p g f z ∂region τ :=
  (lintegral_prod _ (measurable_scoreCost hq hf).aemeasurable).symm

end Morrey

end
end LSV.Calibration.CIR
