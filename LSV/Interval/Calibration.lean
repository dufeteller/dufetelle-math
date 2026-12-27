/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Conditioning
import Foundations.Probability.NonnegativeLocalMartingale

/-!
# From density slices to exact calibration at every maturity

The approximations may start at strictly positive times tending to zero.
Only eventual agreement of the price densities at almost every time and
price is used. Weak continuity supplies all maturities, including time zero.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

/-- Projection of a density on the physical price-factor space. -/
theorem Model.slice_marginal (d : Model) {t : ℝ} (hp : Measurable p)
    (hi : Integrable (Model.slice p t) d.plane)
    (h0 : ∀ᵐ w ∂d.plane, 0 ≤ Model.slice p t w) :
    (d.sliceLaw p t).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal (d.marginal p (t,x))) := by
  have hm : Measurable (Model.slice p t) :=
    hp.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  ext s hs
  rw [Measure.map_apply measurable_fst hs, sliceLaw, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext; simp
  rw [he, Model.plane, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hi.prod_right_ae,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h0)] with x hx h0x
  exact (ofReal_integral_eq_lintegral_ofReal hx h0x).symm

/-- No additional almost-everywhere convergence hypothesis is imposed. -/
theorem DensityLimit.price_density (H : DensityLimit P pn p) (q : ℝ × ℝ → ℝ)
    (hq : ∀ᵐ w ∂d.base, ∀ᶠ n in atTop, d.marginal (pn n) w = q w) :
    ∀ᵐ t ∂d.clock, ∀ᵐ x ∂volume, d.marginal p (t,x) = q (t,x) := by
  obtain ⟨ns,hns,hae⟩ := LSV.weighted_marginal_ae_subsequence pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  have he : d.marginal p =ᵐ[d.base] q := by
    filter_upwards [hae,hq] with w hw hw'
    exact tendsto_nhds_unique hw
      (tendsto_const_nhds.congr' ((hns.tendsto_atTop.eventually hw').mono fun _ he => he.symm))
  rw [d.base_eq] at he
  exact Measure.ae_ae_of_ae_prod he

/-- One curve of joint laws. Although the density relation is only for
almost every time, the projected law agrees with the target at every time. -/
theorem DensityLimit.all_maturities (H : DensityLimit P pn p) (hp : Measurable p)
    (q : ℝ × ℝ → ℝ) (hq : ∀ᵐ w ∂d.base, ∀ᶠ n in atTop, d.marginal (pn n) w = q w)
    (C : ℝ → ProbabilityMeasure (ℝ × ℝ)) (Q : ℝ → ProbabilityMeasure ℝ)
    (hc : ContinuousOn C (Icc 0 d.T)) (hQ : ContinuousOn Q (Icc 0 d.T))
    (hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t)
    (htarget : ∀ᵐ t ∂d.clock, (Q t : Measure ℝ) =
      volume.withDensity (fun x => ENNReal.ofReal (q (t,x)))) :
    ∀ t ∈ Icc 0 d.T, (C t).map Prod.fst = Q t := by
  have ha : ∀ᵐ t ∂d.clock, ∀ᵐ w ∂d.plane, 0 ≤ Model.slice p t w := by
    have h := H.limit_nonnegative
    unfold Model.cylinder at h
    rw [d.base_eq] at h
    have hm := (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm
      MeasurableEquiv.prodAssoc
    exact Measure.ae_ae_of_ae_prod (hm.quasiMeasurePreserving.ae h)
  have heq : (fun t => (C t).map Prod.fst) =ᵐ[d.clock] Q := by
    filter_upwards [hlaw,htarget,H.price_density q hq,d.slice_integrable H.strong.1,ha]
      with t h₁ h₂ h₃ h₄ h₅
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,h₁,h₂,d.slice_marginal hp h₄ h₅]
    exact withDensity_congr_ae (h₃.mono fun _ hx => congrArg ENNReal.ofReal hx)
  have hcont := (ProbabilityMeasure.continuous_map
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).comp_continuousOn hc
  exact fun _ ht => Measure.eqOn_Icc_of_ae_eq volume d.T_pos.ne heq hcont hQ ht

/-- Calibration transfers both the missing marginal integrability and
the constant price expectation. No exponential moment of the bracket is
needed for the local-to-true martingale step. -/
theorem calibrated_price_martingale
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (Q : ι → ProbabilityMeasure ℝ)
    (hcal : ∀ t, μ.map (X t) = (Q t : Measure ℝ))
    (hi : ∀ t, Integrable Real.exp (Q t : Measure ℝ))
    (hc : ∀ s t, s ≤ t → (∫ x, Real.exp x ∂(Q t : Measure ℝ)) =
      ∫ x, Real.exp x ∂(Q s : Measure ℝ))
    (ha : StronglyAdapted F (fun t ω => Real.exp (X t ω)))
    (hl : Locally (fun Z => Martingale Z F μ) F (fun t ω => Real.exp (X t ω)) μ) :
    Martingale (fun t ω => Real.exp (X t ω)) F μ := by
  have hint (t : ι) : Integrable (fun ω => Real.exp (X t ω)) μ := by
    apply (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
      (hX t).aemeasurable).mp
    rw [hcal]
    exact hi t
  have he (t : ι) : (∫ ω, Real.exp (X t ω) ∂μ) =
      ∫ x, Real.exp x ∂(Q t : Measure ℝ) := by
    rw [← hcal,integral_map_of_stronglyMeasurable (hX t) Real.continuous_exp.stronglyMeasurable]
  exact LSV.ae_nonnegative_local_martingale_of_constant_expectation μ F _ ha hint
    (ae_of_all _ fun _ _ => (Real.exp_pos _).le) hl
    (fun s t hst => (he t).trans ((hc s t hst).trans (he s).symm))

end
end LSV.Interval
