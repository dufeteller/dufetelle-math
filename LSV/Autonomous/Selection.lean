/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.LogRegularity

/-!
# Weak existence with logarithmic regularity for a single law
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

variable {φ : ℕ → PlaneTest d} {L : ℝ} {M δ K : ℝ} {p : Cylinder → ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {Z : ScalarRealization A μ}

/-- Projection of the variance-weighted occupation density. -/
def PriceProjection (d : Model) (p : Cylinder → ℝ) (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ᵐ w ∂d.base, Integrable (fun y => d.effective p (w,y)*p (w,y)) d.factor ∧
    (∫ y, d.effective p (w,y)*p (w,y) ∂d.factor) = d.a w * q w

theorem DensityLimit.projection {pn : ℕ → Cylinder → ℝ} (H : DensityLimit P pn p)
    (B : Bounds P D) (A : Target d) (hp : Measurable p) (q : ℝ × ℝ → ℝ)
    (hq : ∀ᵐ w ∂d.base, ∀ᶠ n in atTop, d.marginal (pn n) w = q w) :
    PriceProjection d p q := by
  obtain ⟨hc,hm,_⟩ := H.calibrated B
  obtain ⟨j,hj,h⟩ := LSV.weighted_marginal_ae_subsequence pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  filter_upwards [h,hq,hm,hc.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod (H.effective_fluxes B A hp).1] with w hw he h₁ hi hf
  have hw' : d.marginal p w = q w := tendsto_nhds_unique hw
    (tendsto_const_nhds.congr' ((hj.tendsto_atTop.eventually he).mono fun _ hh => hh.symm))
  change (fun y => d.priceFlux p (w,y)) =ᵐ[d.factor] _ at hf
  refine ⟨(hi.const_mul (d.a w)).congr hf, (integral_congr_ae hf.symm).trans ?_⟩
  simp only [Model.priceFlux]
  rw [integral_const_mul,← hw',← h₁]
  rfl

/-- Auxiliary properties of the particular weak law used for comparison. -/
structure Selected (S : CalibratedSolution A B μ) : Prop where
  projection : PriceProjection d S.p S.target.density.q
  log_regular : ∀ δ > 0, ∀ K > 0, ∀ r : ℝ, B.Allows r →
    LogRegular d.T (d.denominator S.p) δ K r

open Direct Clock

/-- The selected weak law also retains the order-h moment of the variance.
This estimate permits restoring an unbounded price-dependent factor. -/
theorem calibrated_weak_existence_log_moment (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ S : CalibratedSolution A B μ, Selected S ∧
      Integrable (fun w => |d.V w|^B.h) (d.occupation S.p) := by
  obtain ⟨Z,hZ⟩ := A.realization_strip μ hμ.scalar_exp
  obtain ⟨L,hL,hd⟩ := B.plane_dissipation A
  obtain ⟨φ,⟨J⟩⟩ := PlaneTest.complete_family d
  obtain ⟨S,he,hg⟩ := sequence B Z hμ φ hL hd
  obtain ⟨M,hM⟩ := S.estimates Z.density he hg
  obtain ⟨r,hr⟩ := B.some_exponent
  have hv := S.variation_of_scores Z hr.1 (S.score_budget Z hr hM)
  obtain ⟨σ,hσ,p,hi,hs⟩ := S.strong_of_smoothing Z.density B A J
    Z.equation.1.continuousOn hμ.1 hM (S.smoothing_of_variation Z.density hv)
  obtain ⟨H,K,hK⟩ := S.limit_of_strong Z.density he (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation Z.density hg) σ p hi hs
  obtain ⟨u,hu,h₀,ho,_,H'⟩ := H.representative
  obtain ⟨C,h,hp⟩ := limit_equations Z B hμ J S hσ.tendsto_atTop H' hK hu h₀ ho
  have := H'.finite_occupation
  obtain ⟨R,Hlaw,hn⟩ := h.superposition A hp hμ
  obtain ⟨W⟩ := Hlaw.sde A hμ
  have hproj := H'.projection B A hu Z.density.q (by
    rw [d.base_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.ae_clock] with w hw
    exact hσ.tendsto_atTop.eventually
      ((S.eventually_calibrated Z.density w.1 hw).mono fun _ hh => hh.2 w.2))
  obtain ⟨N,_,hN⟩ := B.variance_growth
  have hV : Integrable (fun w => |d.V w|^B.h) (d.occupation u) := by
    refine ((H'.occupation_R hu h₀).const_mul N).mono'
      ((continuous_abs.measurable.comp d.mV).pow_const B.h).aestronglyMeasurable ?_
    filter_upwards [d.occupation_domain u] with w hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hN w hw
  refine ⟨⟨Z,R,u,hu,h₀,?_,W,hn,Hlaw.coefficients,h.denominator,Hlaw.exact_moment,
    Hlaw.projected,Hlaw.true_price hμ,Hlaw.occupation.trans (d.occupation_extended hu),?_,
    fun _ hδ _ ha => S.plane_sobolev Z ha.1 hδ (S.score_budget Z ha hM) hσ H' h⟩,
    ⟨hproj,fun _ hδ _ hk _ ha => S.log_regular ha hδ hk hZ hM hσ.tendsto_atTop H' hu⟩,hV⟩
  · rw [Hlaw.marginal]
    exact congrArg (fun ν : ProbabilityMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ))) h.initial
  filter_upwards [h.density] with t ht
  intro ht'
  exact (Hlaw.marginal ⟨t,ht'⟩).trans (ht.trans (d.sliceLaw_extended u t))

/-- Lemma 3 together with the whole weak-existence conclusion. -/
theorem calibrated_weak_existence_log (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ S : CalibratedSolution A B μ, Selected S := by
  obtain ⟨S,hs,_⟩ := calibrated_weak_existence_log_moment A B μ hμ
  exact ⟨S,hs⟩

end
end LSV.Interval
