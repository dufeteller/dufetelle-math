/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftBound

/-!
# Formula (6.6) for the true flux, uniformly over positive-time bands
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

variable {D : V5.Data} {P : PriceDensity D.T Q} {δ : ℝ}


/-- The two price arguments in the numerator are separated by e√τ.
The density in the denominator is evaluated at the unshifted price. -/
def Translations (T p s R B : ℝ) (q G : Field) : Prop :=
  ∀ τ > 0, 2*τ ≤ T → ∀ e : ℝ, |e| ≤ R →
    (∫⁻ t in Ioc τ (2*τ), ∫⁻ x : ℝ,
      ENNReal.ofReal (|G (t,x+e*√τ)-G (t,x)|^p / (q (t,x))^(p-1))) ≤
        ENNReal.ofReal (B*|e|^(s*p)*τ^(1-p/2))

theorem uniform_translations (A : Elliptic f T) (ht : 0 < T)
    (hL : 0 ≤ L) (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ {D : V5.Data} (H : V5.Target D), Compatible A H →
      (∀ᵐ t ∂volume.restrict (Ioc 0 D.T), SmoothDate D.a s L t) →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} (P : PriceDensity D.T Q), PriceEquation D.a D.T Q →
        Translations D.T p s R B P.q (raw (D := D) P) := by
  obtain ⟨d,M,hd,hM,hi⟩ := uniform_pair_bounds A ht hL hs (p := 2*p) (by linarith)
  obtain ⟨R,B,hR,hR',hB,hc⟩ := DensityWindow.uniform A ht (p := 2*p-1) (by linarith)
  have hm := multiplier_pos hs.1 hd
  refine ⟨R,shiftCost s d p M B,hR,by unfold shiftCost; positivity,?_⟩
  intro D H hh ha Q P hQ τ hτ hT e he
  have heq := hh.1
  subst T
  have hu := hc H.elliptic hh.2 P hQ (√τ) (sqrt_pos.mpr hτ)
    (by rwa [sq_sqrt hτ.le])
  by_cases hz : e = 0
  · subst e
    simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  exact shift_bound H hQ hp hs.1 hd hM hB hτ hT ⟨abs_pos.mpr hz,by linarith⟩
    (hi H hh ha P hQ) hR he hu

/-- French CIR (6.6). In fact one can take every p > 1 and 0 < s < 1. -/
theorem estimate_six_six (H : V5.Target D) (P : PriceDensity D.T Q)
    (hQ : PriceEquation D.a D.T Q) (hh : SpatialHolder D.T D.a s)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ Translations D.T p s R B P.q (raw (D := D) P) := by
  obtain ⟨L,hL,h⟩ := hh
  obtain ⟨R,B,hR,hB,hb⟩ := uniform_translations H.elliptic D.T_pos hL hs hp
  exact ⟨R,B,hR,hB,hb H ⟨rfl,H.elliptic.same⟩ h P hQ⟩

end Morrey

end
end LSV.Calibration.CIR
