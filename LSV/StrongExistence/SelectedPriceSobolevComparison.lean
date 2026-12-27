/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RealReciprocalStripSobolev
import LSV.StrongExistence.PositiveReciprocalStripSobolev
import LSV.StrongExistence.SpecifiedPositivePriceComparison
import LSV.StrongExistence.CanonicalPriceMarginal
import LSV.StrongExistence.GaussianMarginalStrips

/-! The comparison in Proposition 15.4 uses precisely the estimates
proved for the two selected moments in Lemma 15.3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Restrict the mixed estimate on a terminal strip to any shorter
positive-time interval. A zero-length interval has zero measure. -/
theorem PriceInverseRootLocalSobolev.of_terminal_strip_estimates {T p : ℝ} (hp : 0 < p)
    (M : ℝ × ℝ → ℝ) (q : ℝ × ℝ → ℝ≥0∞)
    (hUpper : ∀ δ > 0, ∃ U : ℝ≥0∞, U ≠ ⊤ ∧ ∀ᵐ u ∂volume.restrict (Ioc δ T),
      ∀ᵐ x ∂volume, q (u,x) ≤ U)
    (hEst : ∀ (δ R : ℝ), 0 < δ → δ < T → 0 < R →
      let κ := volume.restrict (Ioc δ T)
      let ξ := volume.restrict (Ioc (-R) R)
      ∃ (f g : ℝ × ℝ → ℝ) (C : ℝ≥0∞), Measurable f ∧ Measurable g ∧ C < ⊤ ∧
        (∀ᵐ u ∂κ, AbsolutelyContinuousOnInterval (fun x => f (u,x)) (-R) R ∧
          (fun x => M (u,x)) =ᵐ[volume.restrict (Icc (-R) R)] (fun x => f (u,x)) ∧
          (fun x => g (u,x)) =ᵐ[ξ] deriv (fun x => f (u,x))) ∧
        (∀ᵐ u ∂κ, (∫⁻ x, ENNReal.ofReal |f (u,x)|^p ∂ξ) ≤ C) ∧
        (∫⁻ u, (∫⁻ x, ENNReal.ofReal |g (u,x)|^p ∂ξ)^(2/p) ∂κ) < ⊤) :
    PriceInverseRootLocalSobolev T M q p := by
  apply PriceInverseRootLocalSobolev.of_mixed_estimates hp M q
  · intro R s t hR hs hst ht
    obtain ⟨U,hU,hb⟩ := hUpper s hs
    refine ⟨U,hU,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hb] with u hu
    exact hu.filter_mono (ae_mono Measure.restrict_le_self)
  · intro R s t hR hs hst ht
    dsimp only
    by_cases h : s < t
    · obtain ⟨f,g,C,hf,hg,hC,hF,hA,hE⟩ := hEst s (R+1) hs (h.trans_le ht) (by linarith)
      have hR' : -(R+1) = -R-1 := by ring
      rw [hR'] at hF hA hE
      have hμ : volume.restrict (Ioc s t) ≤ volume.restrict (Ioc s T) :=
        Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl
      refine ⟨C,f,g,hC.ne,hf,hg,?_,?_,hA.filter_mono (ae_mono hμ),
        ((lintegral_mono' hμ le_rfl).trans_lt hE).ne⟩
      · exact (hF.filter_mono (ae_mono hμ)).mono (fun _ hw => hw.2.1.symm)
      · exact (hF.filter_mono (ae_mono hμ)).mono (fun _ hw => ⟨hw.1,hw.2.2⟩)
    · have hst' := le_antisymm hst (le_of_not_gt h)
      subst t
      refine ⟨0,fun _ => 0,fun _ => 0,ENNReal.zero_ne_top,measurable_const,measurable_const,?_,?_,?_,?_⟩
      all_goals simp

namespace OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- The chosen real weak law supplies the inverse-root and marginal
bounds required by the specified-law comparison. -/
theorem price_inverse_root_local_sobolev
    (H : WholeSpaceFluxCore S) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (β : ℝ) (hβ : 1 < β) :
    PriceInverseRootLocalSobolev d.T (fun w => (Real.sqrt (d.wholeSpaceConditionalMoment S.density w))⁻¹)
      S.priceMarginalDensity (2*β/(1+β)) := by
  apply PriceInverseRootLocalSobolev.of_terminal_strip_estimates
    (by have hβ₀ : 0 < β := zero_lt_one.trans hβ; positivity)
  · exact S.priceMarginalDensity_upper K hK D DD hD hDD hb hsec hc
  · intro δ R hδ hδT hR
    exact conditional_moment_reciprocal_strip_sobolev H hlampos hi₀ h D DD K hK hD hDD hb hsec hc
      β δ R hβ hδ hδT hR

end OriginalLSVCoefficientValues.WholeSpaceDensityCurve
end LSV

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- The normalized price coefficient of the selected positive weak law
satisfies the comparison bounds for every admissible exponent. The
density here represents the price of this same physical path law. -/
theorem PositiveFactorWeakSolution.normalized_price_inverse_root_local_sobolev
    (S : PositiveFactorWeakSolution A P F μ I) (β : ℝ) (hβ : 1 < β) (hβν : β*P.gamma < P.nu) :
    ∃ q : ℝ × ℝ → ℝ≥0∞, Measurable q ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 A.T),
        (S.common.physicalLaw : Measure (PositivePath A.T)).map
          (fun w : PositivePath A.T => (w (scalarTimeClamp A.T A.T_pos.le t)).1) =
            volume.withDensity (fun x => q (t,x))) ∧
      PriceInverseRootLocalSobolev A.T (fun w =>
        (Real.sqrt (positiveModelMoment (F.coefficients 0) S.common.density w))⁻¹)
        q (2*β/(1+β)) := by
  let d := F.coefficients 0
  let Q := scalarPathMarginal A.T A.T_pos.le S.scalarLaw
  obtain ⟨_,rep,hmix⟩ := d.gaussian_mixture_of_score_curve Q S.scalarScore A.D A.DD A.K A.K_nonneg
    A.measurable_D A.measurable_DD A.derivative_bounds A.weak A.continuous_a
  let q := fun w => ENNReal.ofReal (scalarParametrixInitialMixture rep.coefficient (Q 0) w)
  refine ⟨q,hmix.1.ennreal_ofReal,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have hh := congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ))
      (S.calibrated (scalarTimeClamp A.T A.T_pos.le t))
    simp only [ProbabilityMeasure.toMeasure_map,planarPathMarginal_of_mem] at hh
    rw [Measure.map_map measurable_fst (ContinuousMap.measurable_eval _)] at hh
    change _ = (Q (scalarTimeClamp A.T A.T_pos.le t).val : Measure ℝ) at hh
    rw [scalarTimeClamp_value A.T A.T_pos.le t ⟨ht.1.le,ht.2⟩] at hh
    exact hh.trans (hmix.2.2.1 t ht).2.2.2.symm
  · apply PriceInverseRootLocalSobolev.of_terminal_strip_estimates
      (by have hβ₀ : 0 < β := zero_lt_one.trans hβ; positivity)
    · intro δ hδ
      obtain ⟨b,hb,hU⟩ := (hmix.local_density_bounds A.T_pos).1 δ hδ
      refine ⟨b,hb,?_⟩
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      exact ae_of_all _ (hU t (Ioc_subset_Icc_self ht))
    · intro δ R hδ hδT hR
      exact S.normalized_moment_reciprocal_strip_sobolev β δ R hβ hβν hδ hδT hR

/-- The original strict threshold provides the exponent required by
price comparison. -/
theorem PositiveFactorWeakSolution.exists_normalized_price_inverse_root_local_sobolev
    (S : PositiveFactorWeakSolution A P F μ I) :
    ∃ (s : ℝ) (q : ℝ × ℝ → ℝ≥0∞), 1 < s ∧ Measurable q ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 A.T),
        (S.common.physicalLaw : Measure (PositivePath A.T)).map
          (fun w : PositivePath A.T => (w (scalarTimeClamp A.T A.T_pos.le t)).1) =
            volume.withDensity (fun x => q (t,x))) ∧
      PriceInverseRootLocalSobolev A.T (fun w =>
        (Real.sqrt (positiveModelMoment (F.coefficients 0) S.common.density w))⁻¹) q s := by
  obtain ⟨β,hβ,_,hν⟩ := common_exponent P.nu P.gamma P.omega P.gamma_nonneg P.omega_nonneg P.threshold
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hβν : β*P.gamma < P.nu :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right P.omega_nonneg) hβ₀.le).trans_lt hν
  obtain ⟨q,hq,hMarg,hPrice⟩ := S.normalized_price_inverse_root_local_sobolev β hβ hβν
  exact ⟨2*β/(1+β),q,(lt_div_iff₀ (by positivity)).mpr (by linarith),hq,hMarg,hPrice⟩

end LSV.PositiveFactor
