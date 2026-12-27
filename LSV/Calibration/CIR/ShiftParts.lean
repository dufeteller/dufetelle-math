/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftCost

/-!
# Dyadic decomposition of the true flux increment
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


def raw (P : PriceDensity D.T Q) (z : Pt) := P.q z * Score.J D P z

def remainder (P : PriceDensity D.T Q) (s d τ : ℝ) (n : ℕ) :=
  residual s (values Q (Score.J D P) d τ) n (raw (D := D) P)

theorem split_increment (H : V5.Target D) (hQ : PriceEquation D.a D.T Q)
    (hs : 0 < s) (hd : 0 < d) (hτ : 0 < τ) (hT : 2*τ ≤ D.T) (he : 0 < |e|)
    (hl : |e| ≤ radius n) (hu : radius n ≤ 2*|e|) :
    let F := raw (D := D) P
    let r := remainder (D := D) P s d τ n
    let g := scaledSlope Q (Score.J D P) s d τ n
    let x := e*√τ
    ∀ᵐ z ∂region τ, 0 < P.q z ∧ |increment x F z| ≤ (multiplier s d * |e|^s) *
      max (max |translateX x r z| |r z|) |segment x g z| := by
  intro F r g x
  have hi := Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc hτ.le hT)
  have hc : ∀ᵐ z ∂region τ, Fisher.Section D P z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mono hi (Fisher.sections H P hQ))
  filter_upwards [region_dates τ,hc] with z hz ht
  refine ⟨P.positive _ ⟨hτ.trans hz.1,hz.2.trans hT⟩ _,?_⟩
  apply bound_scalar hs hd hτ he hl hu (G := segment x (slopes Q (Score.J D P) d τ n) z)
    _ (segment_scaled Q (Score.J D P) s d τ n x z)
  have hh : values Q (Score.J D P) d τ n (z.1,z.2+x) -
      values Q (Score.J D P) d τ n z = x*segment x (slopes Q (Score.J D P) d τ n) z :=
    smooth_increment H ht (width_pos hd hτ n) x z.2
  have hr := rpow_pos_of_pos (radius_pos n) s
  change _ = _ - _ + x*segment x (slopes Q (Score.J D P) d τ n) z
  rw [← hh]
  simp only [increment,translateX,F,r,remainder,residual,mul_div_cancel₀ _ hr.ne']
  ring

end Morrey

end
end LSV.Calibration.CIR
