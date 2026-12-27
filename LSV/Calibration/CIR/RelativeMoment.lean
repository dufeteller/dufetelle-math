/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeCharge
import LSV.Calibration.CIR.FluxApproximation

/-!
# Time-weighted price moments on one band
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


def Paid (τ B : ℝ) (g : ℝ → ℝ) : Prop :=
  IntegrableOn g (Ioc τ (2*τ)) ∧ (∫ t in Ioc τ (2*τ), g t) ≤ B*τ

def pricePower (Q : ℝ → ProbabilityMeasure ℝ) (m : ℕ) (f : Field) (t : ℝ) :=
  t^m * ∫ x, |f (t,x)|^(m:ℝ) ∂(Q t : Measure ℝ)

def Power (Q : ℝ → ProbabilityMeasure ℝ) (τ : ℝ) (m : ℕ) (B : ℝ) (f : Field) :=
  (∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), Integrable (fun x => |f (t,x)|^(m:ℝ)) (Q t : Measure ℝ)) ∧
  Paid τ B (pricePower Q m f)

theorem power_of_charge (P : PriceDensity T Q) (hτ : 0 < τ) (ht : 2*τ ≤ T)
    (hM : 0 < M) (hc : 0 < c) (hK : 0 < K) (hr : √τ ≤ K*c)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ t ∈ Ioc τ (2*τ), ∀ x, g (t,x) = c*(P.q (t,x)*f (t,x)))
    (hb : bandCost τ m P.q g ≤ ENNReal.ofReal (M*τ^(1-(m:ℝ)/2))) :
    Power Q τ m ((2*K)^(m:ℝ)*M) f := by
  let μ := volume.restrict (Ioc τ (2*τ))
  let E := payment P.q g m
  have hm : Measurable E := (measurable_scoreCost P.measurable hg).lintegral_prod_right'
  have hu : (∫⁻ t, E t ∂μ) ≠ ⊤ := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hu
  have hj := ae_lt_top hm hu
  have hh : ∀ᵐ t ∂μ, Integrable (fun x => |f (t,x)|^(m:ℝ)) (Q t : Measure ℝ) ∧
      (∫ x, |f (t,x)|^(m:ℝ) ∂(Q t : Measure ℝ)) = (E t).toReal/c^(m:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hj] with t ht' hz
    exact price_moment P ⟨hτ.trans ht'.1,ht'.2.trans ht⟩ hf m hc (he t ht') hz.ne
  have hw := (hi.div_const (c^(m:ℝ))).const_mul ((2*τ)^(m:ℝ))
  have hm' : AEStronglyMeasurable (pricePower Q m f) μ :=
    ((measurable_id.pow_const m).aestronglyMeasurable.mul
      (hi.div_const (c^(m:ℝ))).aestronglyMeasurable).congr
        (hh.mono fun t he' => congrArg (t^m * ·) he'.2.symm)
  have hs : ∀ᵐ t ∂μ, ‖pricePower Q m f t‖ ≤ (2*τ)^(m:ℝ)*((E t).toReal/c^(m:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hh] with t ht' hv
    have := hτ.trans ht'.1
    rw [pricePower,hv.2,Real.norm_of_nonneg (by positivity),Real.rpow_natCast (2*τ)]
    gcongr
    exact ht'.2
  have hx := hw.mono' hm' hs
  refine ⟨hh.mono fun _ h => h.1,hx,?_⟩
  refine (integral_mono_ae hx hw (hs.mono fun t h => (le_norm_self _).trans h)).trans ?_
  rw [integral_const_mul,integral_div,integral_toReal hm.aemeasurable hj]
  refine le_trans ?_ (scale_bound hτ hM hc hK hr (Nat.cast_nonneg m))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hb) (by positivity)) (by positivity)

end Morrey

end
end LSV.Calibration.CIR
