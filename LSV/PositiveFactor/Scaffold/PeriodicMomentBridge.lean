/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.PeriodicMoments

/-! generic fixed-index transfers, adapted from the Heston periodic
proofs in the reference repository. No CIR identity is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues

theorem positive_fixed_torus_moment_tail
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    {ι : Type*} (time : ι → Icc (0:ℝ) d.T)
    (r M : ℝ) (hb : ∀ t : ι,
      (∫ z, Real.exp (r*z.2) ∂(Q.law (time t) : Measure (ℝ × ℝ))) ≤ M) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t : ι,
      let L := d.periodicEntropyFamilyLaw hT 1 (by norm_num)
        initial (Q.subsequence j) (time t)
      Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)) (L : Measure (ℝ × ℝ)) ∧
      (∫ z : ℝ × ℝ, Real.exp (r*z.2) ∂(L : Measure (ℝ × ℝ))) ≤ M+1 := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ :=
    actual_centered_periodic_gaussian Q (by norm_num) hi₀
  let a := fun j (t : ι) =>
    d.periodicEntropyFamilyLaw hT 1 (by norm_num) initial (Q.subsequence j) (time t)
  let b := fun t : ι => Q.law (time t)
  have hgauss (t : ι) :
      Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (b t : Measure (ℝ×ℝ)) ∧
      (∫ z, Real.exp (κ*z.2^2) ∂(b t : Measure (ℝ×ℝ))) ≤ B := by
    have hc : Tendsto (fun j => a j t) atTop (𝓝 (b t)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        (fun f => (Q.law_limit f).tendsto_at (time t))
    exact probability_continuous_nonnegative_moment_bound (b t) _ hc
      (fun z : ℝ×ℝ => Real.exp (κ*z.2^2)) (by fun_prop) (fun _ => (Real.exp_pos _).le) B hB
      (fun j => hbudget j (time t))
  obtain ⟨j₀,hj⟩ := uniform_exponential_moment_transfer a b r κ B M hκ hB
    (fun j t => (hbudget j (time t)).1) (fun t => (hgauss t).1)
    (fun j t => (hbudget j (time t)).2) (fun t => (hgauss t).2)
    hb (fun f => (Q.law_limit f).comp time)
  refine ⟨j₀, fun j h jtime => ⟨?_, hj j h jtime⟩⟩
  exact ((gaussian_exp_L2 (a j jtime : Measure (ℝ×ℝ)) r κ B hκ
    (hbudget j (time jtime)).1 (hbudget j (time jtime)).2).1).integrable (by norm_num)

/-- Transfer a uniform outer moment to the actual centered density slices,
with a threshold depending on the outer index and order. -/
theorem positive_fixed_density_moment_tail
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*1*z.2^2))
      (initial : Measure (ℝ × ℝ)))
    (r M : ℝ) (hb : ∀ t : Icc (0:ℝ) d.T,
      (∫ z, Real.exp (r*z.2) ∂(Q.law t : Measure (ℝ × ℝ))) ≤ M) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial (Q.subsequence j)
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)*p (t,z)) volume ∧
        (∫ z : ℝ × ℝ, Real.exp (r*z.2)*p (t,z) ∂volume) ≤ M+1 := by
  obtain ⟨j₀,hj⟩ := positive_fixed_torus_moment_tail Q hi₀ id r M hb
  refine ⟨j₀,?_⟩
  intro j hj₀ p
  let k := Q.subsequence j
  let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
  let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
  let S := F.systems k
  let L := F.limit k
  let hg := d.classicalScalarCurve_profile hT k 1 (by norm_num) initial
  have he : ∀ᵐ t ∂compactTimeMeasure d.T,
      (d.periodicEntropyFamilyLaw hT 1 (by norm_num) initial k t :
        Measure (ℝ × ℝ)) = volume.withDensity (fun z => ENNReal.ofReal (p (t,z))) :=
    S.centeredLaw_density_measure_timewise hg L
  have hp0 : ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), 0 ≤ p (t,z) :=
    Measure.ae_ae_of_ae_prod (d.periodicEntropyFamilyDensity_nonnegative hT 1
      (by norm_num) initial k)
  filter_upwards [he,hp0,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := d.T))]
    with t ht ht0 htT
  have hpm : Measurable (fun z : ℝ × ℝ => p (t,z)) :=
    (S.centeredDensity_measurable L).comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi,hb⟩ := hj j hj₀ ⟨t,htT⟩
  change Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2))
    (d.periodicEntropyFamilyLaw hT 1 (by norm_num) initial k t :
      Measure (ℝ × ℝ)) at hi
  change (∫ z : ℝ × ℝ, Real.exp (r*z.2) ∂(d.periodicEntropyFamilyLaw hT 1
    (by norm_num) initial k t : Measure (ℝ × ℝ))) ≤ M+1 at hb
  rw [ht,integrable_withDensity_iff hpm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    at hi
  rw [ht,integral_withDensity_ofReal volume (fun z => p (t,z)) hpm.aemeasurable ht0] at hb
  refine ⟨hi.congr (ht0.mono (fun z hz => by
    dsimp only
    rw [ENNReal.toReal_ofReal hz])), ?_⟩
  simpa only [smul_eq_mul, mul_comm] using hb

end
end LSV.PositiveFactor.Scaffold
