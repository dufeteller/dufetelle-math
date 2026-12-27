/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CoefficientLimit

/-!
# All four generator fluxes converge in L¹, without a lower bound on the conditional mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

theorem calibrated :
    Strong (D.model P).cylinder (fun n => (D.data P).calibrated (L.pn n)) ((D.data P).calibrated L.p) ∧
    (D.data P).marginal ((D.data P).calibrated L.p) =ᵐ[(D.model P).base] (D.data P).marginal L.p ∧
    (∀ᵐ z ∂(D.model P).cylinder, 0 ≤ (D.data P).calibrated L.p z) ∧
    (∀ n, ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ (D.data P).calibrated (L.pn n) z) ∧
    Integrable (fun z => (D.data P).normalized (point z) * L.p z) (D.model P).cylinder := by
  have h := L.normalized
  have hi := (D.data P).calibrated_mass L.density.1 L.limit_nonnegative h.1
  have hin (n : ℕ) := (D.data P).calibrated_mass (L.density.2.1 n) (L.positive n) (h.2.1 n)
  refine ⟨⟨hi.1,fun n => (hin n).1,?_⟩,hi.2.1,hi.2.2.1,fun n => (hin n).2.2.1,h.1⟩
  exact Calibration.flux_L1_tendsto_nonnegative_marginal L.pn (fun _ => (D.data P).normalized ∘ point)
    L.p ((D.data P).normalized ∘ point) (fun n => (D.data P).marginal (L.pn n)) ((D.data P).marginal L.p)
    L.density.2.1 L.density.1 L.positive L.limit_nonnegative
    (fun _ => (D.data P).ae_variance_positive.mono fun _ hz _ => hz)
    ((D.data P).ae_variance_positive.mono fun _ hz _ => hz)
    h.2.1 h.1 (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl L.density.2.2 h.2.2

/-- All four terms of the generator converge along the very same sequence.
The price drift is minus one half of the first flux. -/
theorem generator_fluxes :
    Strong (D.model P).cylinder (fun n => (D.data P).priceFlux (L.pn n)) ((D.data P).priceFlux L.p) ∧
    Strong (D.model P).cylinder (fun n => (D.data P).driftFlux (L.pn n)) ((D.data P).driftFlux L.p) ∧
    Strong (D.model P).cylinder (fun n => (D.data P).factorFlux (L.pn n)) ((D.data P).factorFlux L.p) ∧
    Strong (D.model P).cylinder (fun n => (D.data P).mixedFlux (L.pn n)) ((D.data P).mixedFlux L.p) := by
  obtain ⟨hc,_,hc0,hcn0,_⟩ := L.calibrated
  have ha (z : Cylinder) (hz : point z ∈ (D.data P).domain) : 0 < (D.data P).a z.1 :=
    (D.target P).amin_pos.trans_le ((D.target P).bounds _ hz.1 _).1
  have ha' : ∀ᵐ z ∂(D.model P).cylinder, |(D.data P).a z.1| ≤ (D.target P).amax := by
    filter_upwards [(D.model P).ae_domain] with z hz
    rw [abs_of_pos (ha z hz)]
    exact ((D.target P).bounds _ hz.1 _).2
  have hx : Strong (D.model P).cylinder (fun n => (D.data P).priceFlux (L.pn n)) ((D.data P).priceFlux L.p) :=
    hc.bounded (fun z => (D.data P).a z.1) ((D.data P).ma.comp measurable_fst) ha'
  have hb := L.drift
  have hy := L.variance
  refine ⟨hx,hb,hy,?_⟩
  have hxy : Strong (D.model P).cylinder
      (fun n z => Real.sqrt ((D.data P).priceFlux (L.pn n) z) * Real.sqrt ((D.data P).factorFlux (L.pn n) z))
      (fun z => Real.sqrt ((D.data P).priceFlux L.p z) * Real.sqrt ((D.data P).factorFlux L.p z)) := by
    refine LSV.sqrt_product_L1_tendsto _ _ _ _ hx.2.1 hy.2.1 hx.1 hy.1
      (fun n => ?_) (fun n => ?_) ?_ ?_ hx.2.2 hy.2.2
    · exact ((D.model P).ae_domain.and (hcn0 n)).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact (L.positive n).mono fun _ hz => mul_nonneg (sq_nonneg _) hz
    · exact ((D.model P).ae_domain.and hc0).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact L.limit_nonnegative.mono fun _ hz => mul_nonneg (sq_nonneg _) hz
  exact hxy.bounded ((D.data P).rho ∘ point) ((D.data P).mrho.comp measurable_point) (K := 1)
    ((D.model P).ae_domain.mono fun _ hz => ((D.data P).correlation _ hz.1 _ _ hz.2).le)
end Limit

end Sequence

end
end LSV.Calibration.CIR
