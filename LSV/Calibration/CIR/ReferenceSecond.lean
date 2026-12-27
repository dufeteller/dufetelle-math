/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceCriterion
import LSV.Calibration.V5.Reduction

/-!
# A Lipschitz representative for the first weak spatial derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)


def SpatialSecond (T : ℝ) (a : Field) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂times T, ∃ u v : ℝ → ℝ,
    SectionDerivative univ (fun x => a (t,x)) u ∧ SectionDerivative univ u v ∧
    ∀ᵐ x ∂volume, |v x| ≤ K

theorem of_second (h : V5.SecondDerivative d) : SpatialSecond d.T d.a := by
  refine ⟨|h.K|,abs_nonneg _,?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self) h.sections]
    with t ht
  exact ⟨_,_,ht.1,ht.2.1,ht.2.2.mono fun _ hx =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hx.trans (le_abs_self _))⟩

theorem weak_equal {f u v : ℝ → ℝ} (hu : SectionDerivative univ f u)
    (hv : SectionDerivative univ f v) : u =ᵐ[volume] v := by
  obtain ⟨g,he,hc,_,hg⟩ := hu.line
  obtain ⟨k,he',hc',_,hk⟩ := hv.line
  have hh := Measure.eq_of_ae_eq (he.trans he'.symm) hc hc'
  subst k
  filter_upwards [hg,hk] with _ hx hy using hx.unique hy

theorem weak_lipschitz {u v : ℝ → ℝ} {K : ℝ} (hv : SectionDerivative univ u v)
    (hk : ∀ᵐ x ∂volume, |v x| ≤ K) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume] u ∧ Continuous g ∧
      ∀ x y, |g x-g y| ≤ K*|x-y| := by
  obtain ⟨g,he,hc,ha,hg⟩ := hv.line
  refine ⟨g,he,hc,fun x y => ?_⟩
  rw [← (ha y x).integral_deriv_eq_sub,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((hg.and hk).mono fun _ hz _ => hz.1.deriv.symm ▸ hz.2)

structure Slope (d : V5.Data) (t L K : ℝ) (g : ℝ → ℝ) : Prop where
  bound : ∀ x, |g x| ≤ L
  lip : ∀ x y, |g x-g y| ≤ K*|x-y|
  agrees : g =ᵐ[volume] fun x => d.ax (t,x)

theorem slopes (h : SpatialSecond d.T d.a) :
    ∃ K ≥ 0, ∀ᵐ t ∂times d.T, ∃ g, Slope d t H.K K g := by
  obtain ⟨K,hk,hh⟩ := h
  refine ⟨K,hk,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with t ht hs
  obtain ⟨u,v,hu,hv,hb⟩ := ht
  obtain ⟨g,he,hc,hl⟩ := weak_lipschitz hv hb
  obtain ⟨ha,hd⟩ := H.sections (Ioc_subset_Icc_self hs)
  have he' := he.trans (weak_equal hu ha)
  have hf : (fun x => min |g x| H.K) = |g| := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ (hc.abs.min continuous_const) hc.abs
    filter_upwards [he',hd] with x hx hy
    exact min_eq_left (hx.symm ▸ hy)
  exact ⟨g,fun x => min_eq_left_iff.mp (congrFun hf x),hl,he'⟩

end Fisher

end
end LSV.Calibration.CIR
