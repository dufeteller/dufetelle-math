/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyLinear

/-!
# Convergence of the calibrated quotient and all four varying generator fluxes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))


abbrev dataAt (L : F.Narrow) (n : ℕ) := (D.withTarget (F.target (L.σ n))).data P

include hi

theorem calibrated :
    Strong (D.model P).cylinder (fun n => (D.data P).calibrated (pn L n)) ((D.data P).calibrated H.p) ∧
    (D.data P).marginal ((D.data P).calibrated H.p) =ᵐ[(D.model P).base] (D.data P).marginal H.p ∧
    (∀ᵐ z ∂(D.model P).cylinder, 0 ≤ (D.data P).calibrated H.p z) ∧
    (∀ n, ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ (D.data P).calibrated (pn L n) z) ∧
    Integrable (fun z => (D.data P).normalized (point z) * H.p z) (D.model P).cylinder := by
  have h := H.normalized hi
  have hi := (D.data P).calibrated_mass H.density.1 H.limit_nonnegative h.1
  have hin (n : ℕ) := (D.data P).calibrated_mass (H.density.2.1 n) ((positive L) n) (h.2.1 n)
  refine ⟨⟨hi.1,fun n => (hin n).1,?_⟩,hi.2.1,hi.2.2.1,fun n => (hin n).2.2.1,h.1⟩
  exact Calibration.flux_L1_tendsto_nonnegative_marginal (pn L) (fun _ => (D.data P).normalized ∘ point)
    H.p ((D.data P).normalized ∘ point) (fun n => (D.data P).marginal (pn L n)) ((D.data P).marginal H.p)
    H.density.2.1 H.density.1 (positive L) H.limit_nonnegative
    (fun _ => (D.data P).ae_variance_positive.mono fun _ hz _ => hz)
    ((D.data P).ae_variance_positive.mono fun _ hz _ => hz)
    h.2.1 h.1 (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl H.density.2.2 h.2.2

/-- All four terms of the generator converge along the very same sequence.
The price drift is minus one half of the first flux. -/
theorem generator_fluxes :
    Strong (D.model P).cylinder (fun n => (dataAt L n).priceFlux (pn L n)) ((D.data P).priceFlux H.p) ∧
    Strong (D.model P).cylinder (fun n => (D.data P).driftFlux (pn L n)) ((D.data P).driftFlux H.p) ∧
    Strong (D.model P).cylinder (fun n => (D.data P).factorFlux (pn L n)) ((D.data P).factorFlux H.p) ∧
    Strong (D.model P).cylinder (fun n => (dataAt L n).mixedFlux (pn L n)) ((D.data P).mixedFlux H.p) := by
  obtain ⟨hc,_,hc0,hcn0,_⟩ := H.calibrated hi
  have ha (z : Cylinder) (hz : point z ∈ (D.data P).domain) : 0 < (D.data P).a z.1 :=
    (D.target P).amin_pos.trans_le ((D.target P).bounds _ hz.1 _).1
  have hn (n : ℕ) (z : Cylinder) (hz : point z ∈ (D.data P).domain) :
      0 < F.a (L.σ n) z.1 :=
    (F.target _).positive.trans_le ((F.target _).bounds _ hz.1 _).1
  have hbnd (n : ℕ) : ∀ᵐ z ∂(D.model P).cylinder, |F.a (L.σ n) z.1| ≤ D.H.hi := by
    filter_upwards [(D.model P).ae_domain] with z hz
    rw [abs_of_pos (hn n z hz),← (F.same (L.σ n)).2.1]
    exact ((F.target _).bounds _ hz.1 _).2
  have ht := LSV.bounded_multiplier_L1_of_ae_bound
    (fun n => (D.data P).calibrated (pn L n)) (fun n z => F.a (L.σ n) z.1)
    ((D.data P).calibrated H.p) (fun z => D.a z.1) D.H.hi hc.2.1 hc.1
    (fun n => ((F.target _).measurable.comp measurable_fst).aestronglyMeasurable)
    (D.H.measurable.comp measurable_fst).aestronglyMeasurable hbnd
    ((D.model P).ae_domain.mono fun z hz => (F.limit hz.1 z.1.2).comp L.strict.tendsto_atTop)
    hc.2.2
  have hx : Strong (D.model P).cylinder (fun n => (dataAt L n).priceFlux (pn L n))
      ((D.data P).priceFlux H.p) :=
    ⟨ht.1,fun n => (hc.2.1 n).bdd_mul ((F.target (L.σ n)).measurable.comp
      measurable_fst).aestronglyMeasurable (by simp only [Real.norm_eq_abs]; exact hbnd n),ht.2⟩
  have hb := H.drift hi
  have hy := H.variance hi
  refine ⟨hx,hb,hy,?_⟩
  have hxy : Strong (D.model P).cylinder
      (fun n z => Real.sqrt ((dataAt L n).priceFlux (pn L n) z) * Real.sqrt ((D.data P).factorFlux (pn L n) z))
      (fun z => Real.sqrt ((D.data P).priceFlux H.p z) * Real.sqrt ((D.data P).factorFlux H.p z)) := by
    refine LSV.sqrt_product_L1_tendsto _ _ _ _ hx.2.1 hy.2.1 hx.1 hy.1
      (fun n => ?_) (fun n => ?_) ?_ ?_ hx.2.2 hy.2.2
    · exact ((D.model P).ae_domain.and (hcn0 n)).mono fun z hz => mul_nonneg (hn n z hz.1).le hz.2
    · exact ((positive L) n).mono fun _ hz => mul_nonneg (sq_nonneg _) hz
    · exact ((D.model P).ae_domain.and hc0).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact H.limit_nonnegative.mono fun _ hz => mul_nonneg (sq_nonneg _) hz
  exact hxy.bounded ((D.data P).rho ∘ point) ((D.data P).mrho.comp measurable_point) (K := 1)
    ((D.model P).ae_domain.mono fun _ hz => ((D.data P).correlation _ hz.1 _ _ hz.2).le)
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
