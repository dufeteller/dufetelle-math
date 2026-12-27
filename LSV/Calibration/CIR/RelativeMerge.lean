/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeCover
import LSV.Calibration.CIR.RelativeBlock

/-!
# Joining the regularized fluxes without time derivatives at the joins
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


def join (r : ℝ → ℝ) (U : ℝ → ℕ → Field) (n : ℕ) : Field := fun z => U (r z.1) n z

theorem join_band {r : ℝ → ℝ} {U Y : ℝ → ℕ → Field}
    (hr : ∀ t ∈ Ioc τ (2*τ), r t = τ) (h : OnBand Q q J m s B τ (U τ) (Y τ)) :
    OnBand Q q J m s B τ (join r U) (join r Y) := by
  intro n
  obtain ⟨hd,hi,hb⟩ := h n
  have hl (W : ℝ → ℕ → Field) (t : ℝ) : line (join r W n) t = line (W (r t) n) t := rfl
  have he : (fun t => t^m * Flux.cost m s Q J (U τ) (Y τ) n t) =ᵐ[volume.restrict (Ioc τ (2*τ))]
      fun t => t^m * Flux.cost m s Q J (join r U) (join r Y) n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Flux.cost,hl,hr _ ht]
  refine ⟨?_,hi.congr he, (integral_congr_ae he).symm.le.trans hb⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hd] with t ht hx
  simpa only [Valid,hl,join,hr _ ht] using hx

theorem merge (ht : 0 < T) (P : PriceDensity T Q) (hm : 2 < (m:ℝ))
    (hs : 1/2+1/(m:ℝ) < s) {U Y : ℝ → ℕ → Field}
    (hi : ∀ᵐ t ∂times T, Integrable (line J t) (Q t : Measure ℝ) ∧
      Integrable (fun x => |J (t,x)|^(m:ℝ)) (Q t : Measure ℝ))
    (hj : IntegrableOn (pricePower Q m J) (Ioc 0 T))
    (h : ∀ τ > 0, 2*τ ≤ T → OnBand Q P.q J m s B τ (U τ) (Y τ)) :
    Nonempty (Flux.Approximation T Q J m) := by
  obtain ⟨r,hr⟩ := partition ht
  have hh (j : ℕ) := join_band (U := U) (Y := Y) (hr j)
    (h _ (edge_pos ht j) (edge_le ht j))
  have hg (n : ℕ) := paid_sum ht
    (u := fun t => t^m * Flux.cost m s Q J (join r U) (join r Y) n t)
    (fun t ht => mul_nonneg (pow_nonneg ht.1.le _) Flux.amount_nonneg) (fun j => (hh j n).2)
  refine ⟨m,s,hm,hs,P,join r U,join r Y,hi,?_,hj,fun n => (hg n).1,_,fun n => (hg n).2⟩
  intro n
  rw [cover ht]
  exact (ae_restrict_iUnion_iff _ _).mpr fun j => (hh j n).1

include H hQ in
theorem initial_power (hm : 2 < (m:ℝ)) :
    (∀ᵐ t ∂times D.T, Integrable (line (Score.J D P) t) (Q t : Measure ℝ) ∧
      Integrable (fun x => |Score.J D P (t,x)|^(m:ℝ)) (Q t : Measure ℝ)) ∧
    IntegrableOn (pricePower Q m (Score.J D P)) (Ioc 0 D.T) := by
  obtain ⟨hi,hj,_⟩ := Score.moments H P hQ (by linarith : 1 ≤ (m:ℝ))
  have he (t : ℝ) (ht : 0 < t) (x : ℝ) :
      |t * Score.J D P (t,x)|^(m:ℝ) = t^m * |Score.J D P (t,x)|^(m:ℝ) := by
    rw [abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _),Real.rpow_natCast t]
  constructor
  · filter_upwards [hi,ae_restrict_mem measurableSet_Ioc,Fisher.sections H P hQ] with t ha ht hs
    refine ⟨hs.flux,(ha.div_const (t^m)).congr (ae_of_all _ fun x => ?_)⟩
    dsimp only
    rw [he t ht.1,mul_div_cancel_left₀ _ (pow_pos ht.1 m).ne']
  refine hj.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [pricePower,he t ht.1,integral_const_mul]

end Morrey

end
end LSV.Calibration.CIR
