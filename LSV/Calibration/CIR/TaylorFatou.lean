/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorConvex
import LSV.Calibration.CIR.TrueLimit

/-!
# Closure of the flux bound under almost everywhere convergence
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}


variable {G : ℕ → Field} {A : ℝ≥0∞}

theorem band_fatou (hp : 0 ≤ p) (hq : Measurable q)
    (hg : ∀ n, Measurable (G n))
    (hf : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), ∀ᵐ x ∂volume,
      Tendsto (fun n => G n (t,x)) atTop (𝓝 (f (t,x))))
    (hc : ∀ᶠ n in atTop, bandCost τ p q (G n) ≤ A) : bandCost τ p q f ≤ A := by
  have hm (n : ℕ) : Measurable (scoreCost p q (G n)) := measurable_scoreCost hq (hg n)
  have he (n : ℕ) : Measurable (payment q (G n) p) := (hm n).lintegral_prod_right'
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) he).trans
    (liminf_le_of_frequently_le' hc.frequently))
  filter_upwards [hf] with t ht
  have hx (n : ℕ) : Measurable (fun x => scoreCost p q (G n) (t,x)) :=
    (hm n).comp (measurable_const.prodMk measurable_id)
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le (u := atTop) hx)
  filter_upwards [ht] with x h
  have hh : Tendsto (fun n => scoreCost p q (G n) (t,x)) atTop
      (𝓝 (scoreCost p q f (t,x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((h.abs.rpow_const (Or.inr hp)).div_const _)
  exact hh.liminf_eq.ge

def ratio (s : ℝ) := (1/2:ℝ)^s

theorem ratio_range (hs : 0 < s) : ratio s ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity,Real.rpow_lt_one (by norm_num) (by norm_num) hs⟩

def stepField (s : ℝ) (G : ℕ → Field) (n : ℕ) : Field :=
  fun z => (G (n+1) z-G n z)/((1-ratio s)*radius n^s)

def residual (s : ℝ) (G : ℕ → Field) (n : ℕ) (f : Field) : Field :=
  fun z => (f z-G n z)/radius n^s

theorem residual_cons (hs : 0 < s) (G : ℕ → Field) (n : ℕ) (f : Field) :
    residual s G n f = blend (ratio s) (stepField s G n) (residual s G (n+1) f) := by
  have he : radius (n+1)^s = radius n^s*ratio s := by
    unfold radius ratio
    rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num)]
  have h₀ := (ratio_range hs).1
  have h₁ := sub_pos.mpr (ratio_range hs).2
  have hr := rpow_pos_of_pos (radius_pos n) s
  funext z
  unfold residual blend stepField
  rw [he]
  field_simp
  ring

end Morrey

end
end LSV.Calibration.CIR
