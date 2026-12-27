/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftEstimate

/-!
# Weighted Lp estimates for a sum of three increments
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


variable {u v w : Field} {K : ℝ} {A : ℝ≥0∞}

theorem point_cost (hp : 0 < p) (hK : 0 ≤ K) (hg : 0 < g z)
    (h : |f z| ≤ K * max (max |u z| |v z|) |w z|) :
    scoreCost p g f z ≤ ENNReal.ofReal (K^p) *
      (scoreCost p g u z + scoreCost p g v z + scoreCost p g w z) := by
  have hh (a : Field) (ha : |f z| ≤ K*|a z|) :
      scoreCost p g f z ≤ ENNReal.ofReal (K^p) * scoreCost p g a z := by
    unfold scoreCost
    rw [← ENNReal.ofReal_mul (by positivity),← mul_div_assoc,← mul_rpow hK (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (rpow_le_rpow (abs_nonneg _) ha hp.le) (by positivity))
  rcases max_choice (max |u z| |v z|) |w z| with he | he
  · rw [he] at h
    rcases max_choice |u z| |v z| with h' | h'
    · rw [h'] at h
      exact (hh u h).trans (mul_le_mul_right
        ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)) _)
    rw [h'] at h
    exact (hh v h).trans (mul_le_mul_right
      ((le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)) _)
  rw [he] at h
  exact (hh w h).trans (mul_le_mul_right (by simp) _)

theorem triple_band (hp : 0 < p) (hK : 0 ≤ K) (hg : Measurable g) (hf : Measurable f)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (h : ∀ᵐ z ∂region τ, 0 < g z ∧ |f z| ≤ K * max (max |u z| |v z|) |w z|)
    (h₁ : bandCost τ p g u ≤ A) (h₂ : bandCost τ p g v ≤ A) (h₃ : bandCost τ p g w ≤ A) :
    bandCost τ p g f ≤ ENNReal.ofReal (K^p)*(A+A+A) := by
  rw [cost_region _ _ hg hf]
  rw [cost_region _ _ hg hu] at h₁
  rw [cost_region _ _ hg hv] at h₂
  rw [cost_region _ _ hg hw] at h₃
  have hm := measurable_scoreCost (p := p) hg hu
  have hn := measurable_scoreCost (p := p) hg hv
  have he := lintegral_mono_ae (h.mono fun z hz => point_cost hp hK hz.1 hz.2)
  erw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hm.add hn),
    lintegral_add_left hm] at he
  exact he.trans (mul_le_mul_right (add_le_add (add_le_add h₁ h₂) h₃) _)

end Morrey

end
end LSV.Calibration.CIR
