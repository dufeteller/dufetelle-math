/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogRegularity

/-!
# A weak solution with price projection and Lemma 4 for the same density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {p : Cylinder → ℝ}

def PriceProjection (d : Data) (p : Cylinder → ℝ) (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ᵐ w ∂d.scalarModel.base, Integrable (fun y => d.effective p (w,y)*p (w,y)) d.scalarModel.factor ∧
    (∫ y, d.effective p (w,y)*p (w,y) ∂d.scalarModel.factor) = d.a w * q w

theorem DensityLimit.projection {pn : ℕ → Cylinder → ℝ} (H : DensityLimit P pn p)
    (B : Bounds P D) (A : Target d) (hp : Measurable p) (q : ℝ × ℝ → ℝ)
    (hq : ∀ᵐ w ∂d.scalarModel.base, ∀ᶠ n in atTop, d.marginal (pn n) w = q w) :
    PriceProjection d p q := by
  obtain ⟨hc,hm,_⟩ := H.calibrated B
  obtain ⟨j,hj,h⟩ := LSV.weighted_marginal_ae_subsequence pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  filter_upwards [h,hq,hm,hc.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod (H.effective_fluxes B A hp).1] with w hw he h₁ hi hf
  have hw' : d.marginal p w = q w := tendsto_nhds_unique hw
    (tendsto_const_nhds.congr' ((hj.tendsto_atTop.eventually he).mono fun _ hh => hh.symm))
  change (fun y => d.priceFlux p (w,y)) =ᵐ[d.scalarModel.factor] _ at hf
  refine ⟨(hi.const_mul (d.a w)).congr hf, (integral_congr_ae hf.symm).trans ?_⟩
  simp only [Data.priceFlux]
  rw [integral_const_mul,← hw',← h₁]
  rfl


structure Selected (S : Solution A B μ Q) : Prop where
  density : ∃ q : Interval.PriceDensity d.T Q, PriceProjection d S.p q.q
  log_regular : ∀ δ > 0, ∀ K > 0, ∀ r : ℝ, B.Allows r →
    Interval.LogRegular d.T (d.denominator S.p) δ K r

variable {S : Solution A B μ Q}

def Selected.q (h : Selected S) := Classical.choose h.density

theorem Selected.projection (h : Selected S) : PriceProjection d S.p h.q.q :=
  Classical.choose_spec h.density

theorem selected_of_score {Ω : Type*} [MeasurableSpace Ω]
    {Z : Coupling d μ Ω} (H : Target d) (Y : ScoreData B Z.Q) (hμ : P.Initial μ)
    (eq : PriceEquation d.a d.T Z.Q)
    (price : ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Z.Q 0 : Measure ℝ)) :
    ∃ S : Solution H B μ Z.Q, Selected S := by
  obtain ⟨φ,hφ⟩ := Tests.exists_core
  obtain ⟨F,hd⟩ := sequence_dissipation H Y hμ eq φ
  obtain ⟨R⟩ := F.limit_exists hφ
  obtain ⟨S,hS,_⟩ := R.solution hφ hμ eq price
  refine ⟨S,⟨Y.q,?_⟩,?_⟩
  · rw [hS]
    apply R.density.projection B H R.measurable
    rw [d.scalarModel.base_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.scalarModel.ae_clock] with w hw
    exact Eventually.of_forall fun n => (F.marginal _ hw w.2).2
  rw [hS]
  exact fun _ hδ _ hK _ hr => R.log_regular hd hδ hK hr

theorem selected_smooth (H : Target d) (J : SecondDerivative d)
    (B : Bounds P D) (hμ : P.Initial μ)
    (hc : ∀ Z : Coupling d μ (PriceSpace d), PriceEquation d.a d.T Z.Q →
      B.ScaleIntegrable Z.Q) :
    ∃ (Q : ℝ → ProbabilityMeasure ℝ) (S : Solution H B μ Q),
      Selected S ∧ B.ScaleIntegrable Q ∧ S.Calibrated := by
  obtain ⟨Z,eq,⟨Y⟩,price⟩ := H.scored_coupling J B hμ
  obtain ⟨S,hS⟩ := selected_of_score H Y hμ eq price
  exact ⟨_,S,hS,hc Z eq,S.calibrated (hc Z eq)⟩

end
end LSV.Calibration.V5
