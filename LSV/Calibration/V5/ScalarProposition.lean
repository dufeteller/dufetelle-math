/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarBands
import LSV.Calibration.V5.JointDensity

/-!
# Proposition 1 on the original Borel-in-time Lipschitz target
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {Q : ℝ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem Coupling.initial_price {Ω : Type*} [MeasurableSpace Ω] (Z : Coupling d μ Ω) :
    Z.Q 0 = μ.map Prod.fst := by
  apply Subtype.ext
  change (Z.Q 0 : Measure ℝ) = (μ.map Prod.fst : Measure ℝ)
  rw [← Z.price,ProbabilityMeasure.toMeasure_map,← Z.joint,Measure.map_map measurable_fst Z.mw]
  exact Measure.map_congr Z.initial

theorem Target.unique_prices (H : Target d) {R : ℝ → ProbabilityMeasure ℝ}
    (hQ : PriceEquation d.a d.T Q) (hR : PriceEquation d.a d.T R) (h₀ : Q 0 = R 0)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) : Q t = R t := by
  rcases ht.1.eq_or_lt with he|he
  · exact he ▸ h₀
  apply Subtype.ext
  change (Q t : Measure ℝ) = (R t : Measure ℝ)
  rw [← ((H.gaussian hQ).2.2.1 t ⟨he,ht.2⟩).2.2.2,
    ← ((H.gaussian hR).2.2.1 t ⟨he,ht.2⟩).2.2.2,h₀]

def Target.prices (H : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  (Classical.choose (H.coupling μ)).Q

theorem Target.prices_eq (H : Target d) {Ω : Type*} [MeasurableSpace Ω] (Z : Coupling d μ Ω)
    (hQ : PriceEquation d.a d.T Z.Q) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    H.prices μ t = Z.Q t :=
  H.unique_prices (Classical.choose_spec (H.coupling μ)) hQ
    ((Classical.choose (H.coupling μ)).initial_price.trans Z.initial_price.symm) ht

/-- All conclusions refer to the same representative and its Borel score. -/
structure ScalarRegular (H : Target d) (q : Interval.PriceDensity d.T Q) : Prop where
  equation : PriceEquation d.a d.T Q
  gaussian : HasPositiveGaussianMixtureCurve Q d.a d.T
  joint : ContinuousOn q.q (Ioc 0 d.T ×ˢ univ)
  strip : ∀ δ > 0, ∀ R : ℝ, ∃ c : ℝ, 0 < c ∧
    ∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-R) R, c ≤ q.q (t,x)
  w11 : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    Integrable (fun x => q.q (t,x)) ∧ Integrable (fun x => q.q (t,x)*q.score (t,x)) ∧
      SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x)*q.score (t,x))
  moments : ∀ p : ℝ, 1 ≤ p → ∃ K : ℝ, 0 < K ∧ ScoreBands d.T p K (scorePower q p)

theorem Target.scalar_regular (H : Target d) (hQ : PriceEquation d.a d.T Q)
    (q : Interval.PriceDensity d.T Q) : ScalarRegular H q := by
  refine ⟨hQ,H.gaussian hQ,H.joint hQ q,fun _ hδ _ => H.strip hQ q hδ,?_,?_⟩
  · obtain ⟨_,_,hh⟩ := H.elliptic.scores d.T_pos (le_refl (1:ℝ))
    have ht : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), t ∈ Ioc 0 d.T := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [ht,(hh hQ q).2] with t ht h
    refine ⟨q.integrable t ht,?_,h.1⟩
    have hi := h.2
    simp only [Real.rpow_one] at hi
    have hm : Measurable (fun x => q.score (t,x)) :=
      q.score_measurable.comp (measurable_const.prodMk measurable_id)
    have hu : Integrable (fun x => q.score (t,x)) (Q t : Measure ℝ) :=
      hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)
    rw [← q.law t ht,integrable_withDensity_iff_integrable_smul'
      (q.continuous t ht).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hu
    exact hu.congr (ae_of_all _ fun x => by
      dsimp only
      rw [ENNReal.toReal_ofReal (q.positive t ht x).le,smul_eq_mul])
  intro p hp
  obtain ⟨K,hK,hh⟩ := H.elliptic.scores d.T_pos hp
  exact ⟨K,hK,(hh hQ q).1⟩

theorem Target.scalar_proposition (H : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) :
    H.prices μ 0 = μ.map Prod.fst ∧
    ∃ q : Interval.PriceDensity d.T (H.prices μ), ScalarRegular H q := by
  have he : PriceEquation d.a d.T (H.prices μ) := Classical.choose_spec (H.coupling μ)
  obtain ⟨q⟩ := Interval.priceDensity_of_kernel (H.elliptic.kernel d.T_pos.le) (H.gaussian he)
  exact ⟨(Classical.choose (H.coupling μ)).initial_price,q,H.scalar_regular he q⟩

theorem Target.score_data (H : Target d) (B : Bounds P D) (hQ : PriceEquation d.a d.T Q)
    (q : Interval.PriceDensity d.T Q) : Nonempty (ScoreData B Q) := by
  obtain ⟨K,hK,h⟩ := H.elliptic.scores d.T_pos (by linarith [B.order_gt] : 1 ≤ B.order)
  obtain ⟨he,hs⟩ := h hQ q
  exact score_data_of_bands B q hQ.1 q.score_measurable (hs.mono fun _ hh => hh.1)
    (hs.mono fun _ hh => hh.2) hK.le he

end
end LSV.Calibration.V5
