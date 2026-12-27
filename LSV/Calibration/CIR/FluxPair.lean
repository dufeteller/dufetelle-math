/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxBlock

/-!
# Testing a weak flux against adjacent compensated logarithms
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
namespace Flux
variable {p s ε H : ℝ} {μ : Measure ℝ} {J U V : ℝ → ℝ} {n j : ℕ}

variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ) (B : Barrier A.P A.U)


def sample (μ : Measure ℝ) (J : ℝ → ℝ) (j : ℕ) :=
  ∫ x, J x * A.motion (t,v,x) (radius j) ∂μ

def reference (μ : Measure ℝ) (V : ℝ → ℝ) := ∫ x, V x * A.logMean t v x ∂μ

def pair (n j : ℕ) (s : ℝ) (J U V : ℝ → ℝ) (x : ℝ) :=
  radius n^s * error s n J U x * A.motion (t,v,x) (radius j) +
    radius n^(s-1) * slope s n V x * (A.logMean t v x - A.proxy (t,v,x) (radius j))

theorem Block.test (b : Block p s n μ J U V) (hw : A.U.mode = .plain) (hi : Integrable J μ)
    (j : ℕ) :
    sample A t v μ J j + reference A t v μ V = ∫ x, pair A t v n j s J U V x ∂μ := by
  let f x := A.proxy (t,v,x) (radius j)
  have hr := radius_pos j
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (A.proxy_diff t v hr x).continuousAt
  obtain ⟨C,hC⟩ := A.proxy_bound t v hr
  have hu := b.flux.mul_bdd (g := f) hc.aestronglyMeasurable (ae_of_all _ hC)
  have hv := b.derivative.mul_bdd (g := f) hc.aestronglyMeasurable (ae_of_all _ hC)
  have hj := A.motion_pair_integrable hw t v hi hr
  have hk := A.motion_pair_integrable hw t v b.flux hr
  have he := b.parts (A.proxy_section t v hw hr) hu hv hk
  obtain ⟨D,hD⟩ := A.logMean_bound t v
  have hl := b.derivative.mul_bdd (A.logMean_continuous t v).aestronglyMeasurable (ae_of_all _ hD)
  have hpos := radius_pos n
  have ht : pair A t v n j s J U V = fun x =>
      (J x*A.motion (t,v,x) (radius j) - U x*A.motion (t,v,x) (radius j)) +
      (V x*A.logMean t v x - V x*f x) := by
    funext x
    rw [pair,error,slope,mul_div_cancel₀ _ (rpow_pos_of_pos hpos _).ne',
      mul_div_cancel₀ _ (rpow_pos_of_pos hpos _).ne',sub_mul,mul_sub]
  erw [ht,integral_add (hj.sub hk) (hl.sub hv),
    integral_sub hj hk,integral_sub hl hv,he]
  unfold sample reference f
  ring

variable (hw : A.U.mode = .plain) (hb : B.Polynomial)

include hw hb in
theorem pair_bound (hp : 2 < p) (hε : 0 < ε) (hj : j = n ∨ j = n+1)
    (s : ℝ) (J U V : ℝ → ℝ) (x : ℝ) :
    |pair A t v n j s J U V x| ≤ fee p s n *
      charge p (Truncation.cap A.P.ν) ε (A.expense (t,v,x) B)
        (error s n J U x) (slope s n V x) := by
  have hr := radius_pos j
  have hc := Truncation.cap_pos A.P.positive
  obtain ⟨he,hx,_,_⟩ := A.expense_bounds (t,v,x) B
  obtain ⟨hv,hi,hu⟩ := A.truncation_estimates (t,v,x) B hb hw hr
  have hd : 0 < A.inverseR (t,v,x) (radius j) :=
    div_pos (A.M_pos _) (A.denom_pos _ hr)
  exact scaled_charge hp hε he.le hj hd hi hu
    ((A.motion_cost _ hw hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hc.le) hd.le)) hv s _ _

end Flux

end
end LSV.Calibration.CIR
