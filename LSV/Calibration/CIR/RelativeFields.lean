/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeSquare

/-!
# Normalized flux and derivative on a single band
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

variable {J : Field} {A : ℝ≥0∞}

variable {g : Field} {m : ℕ}

open Flux (line cost)
variable {W V : ℕ → Field}


def approx (Q : ℝ → ProbabilityMeasure ℝ) (q J : Field) (d τ : ℝ) (n : ℕ) : Field :=
  fun z => values Q J d τ n z / q z

def diff (Q : ℝ → ProbabilityMeasure ℝ) (q J : Field) (d τ : ℝ) (n : ℕ) : Field :=
  fun z => slopes Q J d τ n z / q z

def err (J : Field) (s : ℝ) (W : ℕ → Field) (n : ℕ) : Field :=
  fun z => (J z-W n z)/radius n^s

def dx (s : ℝ) (V : ℕ → Field) (n : ℕ) : Field :=
  fun z => V n z/radius n^(s-1)

theorem PairBounds.fields (P : PriceDensity T Q) (hQ : Continuous Q) (hJ : Measurable J)
    (h : PairBounds T (m:ℝ) s d M Q P.q J) (hs : 0 < s) (hd : 0 < d) (hM : 0 < M)
    (hτ : 0 < τ) (ht : 2*τ ≤ T) (n : ℕ) :
    Power Q τ m ((2*√T)^(m:ℝ)*M) (err J s (approx Q P.q J d τ) n) ∧
    Power Q τ m ((2*(factor s d)⁻¹)^(m:ℝ)*M) (dx s (diff Q P.q J d τ) n) := by
  obtain ⟨hb,hb'⟩ := h τ hτ ht n
  have ht' : 0 < T := by linarith
  have hs₀ := sub_pos.mpr (ratio_range hs).2
  have hc : 0 < factor s d := by unfold factor; positivity
  have h₀ (t : ℝ) (ht₀ : t ∈ Ioc τ (2*τ)) (x : ℝ) :=
    P.positive t ⟨hτ.trans ht₀.1,ht₀.2.trans ht⟩ x
  obtain ⟨hu,hv⟩ := smooth_meas hQ hJ (width d τ n)
  constructor
  · refine power_of_charge P hτ ht hM one_pos (sqrt_pos.mpr ht')
      (by rw [mul_one]; exact sqrt_le_sqrt (by linarith)) ?_ ?_ ?_ hb
    · exact (hJ.sub (hu.div P.measurable)).div_const _
    · exact ((P.measurable.mul hJ).sub hu).div_const _
    intro t ht₀ x
    have := h₀ t ht₀ x
    unfold residual err approx
    field_simp
  refine power_of_charge P hτ ht hM (mul_pos hc (sqrt_pos.mpr hτ)) (inv_pos.mpr hc)
    (by rw [inv_mul_cancel_left₀ hc.ne']) ?_ ?_ ?_ hb'
  · exact (hv.div P.measurable).div_const _
  · exact measurable_const.mul (hv.div_const _)
  intro t ht₀ x
  have := h₀ t ht₀ x
  unfold scaledSlope dx diff
  field_simp

def Valid (Q : ℝ → ProbabilityMeasure ℝ) (q J : Field) (m : ℕ) (s : ℝ)
    (W V : ℕ → Field) (n : ℕ) (t : ℝ) :=
  SectionDerivative univ (fun x => q (t,x)*W n (t,x)) (fun x => q (t,x)*V n (t,x)) ∧
    Integrable (line (W n) t) (Q t : Measure ℝ) ∧
    Integrable (line (V n) t) (Q t : Measure ℝ) ∧
    Integrable (fun x => |Flux.error s n (line J t) (line (W n) t) x|^(m:ℝ)) (Q t : Measure ℝ) ∧
    Integrable (fun x => Flux.slope s n (line (V n) t) x^2) (Q t : Measure ℝ)

def OnBand (Q : ℝ → ProbabilityMeasure ℝ) (q J : Field) (m : ℕ) (s B τ : ℝ)
    (W V : ℕ → Field) :=
  ∀ n, (∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), Valid Q q J m s W V n t) ∧
    Paid τ B (fun t => t^m * cost m s Q J W V n t)

end Morrey

end
end LSV.Calibration.CIR
