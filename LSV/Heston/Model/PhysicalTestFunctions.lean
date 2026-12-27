/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.CalibratedLaws
import LSV.Heston.Limits.CommonOccupation
import LSV.Heston.Model.PhysicalDensity
import LSV.Heston.CIR.Generator
import LSV.SpatialGaussianTestConvolution
import LSV.SpatialSmoothCutoffBudgets
import LSV.PlanarStoppedPastTests
import LSV.PlanarBorelGeneratorMartingale

open scoped ContDiff
namespace LSV.Heston

noncomputable section

/-- Pull a smooth physical test back along the logarithmic factor coordinates. -/
def physicalTestPullback (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  φ (z.1, Real.exp z.2)

theorem physicalTestPullback_smooth (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (physicalTestPullback φ) :=
  hφ.comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))

theorem physicalTestPullback_partialX (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    partialX (physicalTestPullback φ) = physicalTestPullback (partialX φ) := by
  funext z
  exact (smooth_slice_derivative_x _ (physicalTestPullback_smooth φ hφ) z.1 z.2).unique
    (smooth_slice_derivative_x φ hφ z.1 (Real.exp z.2))

theorem physicalTestPullback_partialY (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    partialY (physicalTestPullback φ) =
      fun z => physicalTestPullback (partialY φ) z * Real.exp z.2 := by
  funext z
  exact (smooth_slice_derivative_y _ (physicalTestPullback_smooth φ hφ) z.1 z.2).unique
    ((smooth_slice_derivative_y φ hφ z.1 (Real.exp z.2)).comp z.2 (Real.hasDerivAt_exp z.2))

theorem physicalTestPullback_partialYY (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    partialY (partialY (physicalTestPullback φ)) =
      fun z => physicalTestPullback (partialY (partialY φ)) z * (Real.exp z.2)^2 +
        physicalTestPullback (partialY φ) z * Real.exp z.2 := by
  rw [physicalTestPullback_partialY φ hφ]
  funext z
  have hd := smooth_slice_derivative_y _ ((physicalTestPullback_smooth _
    (smooth_partialY φ hφ)).mul (Real.contDiff_exp.comp contDiff_snd)) z.1 z.2
  have he := (smooth_slice_derivative_y _ (physicalTestPullback_smooth _
    (smooth_partialY φ hφ)) z.1 z.2).mul (Real.hasDerivAt_exp z.2)
  rw [physicalTestPullback_partialY _ (smooth_partialY φ hφ)] at he
  refine (hd.unique he).trans ?_
  dsimp only
  ring

/-- Physical test derivatives weighted by the Jacobian of the exponential. -/
def physicalTestWeightedJet (φ : ℝ × ℝ → ℝ) : Fin 6 → ℝ × ℝ → ℝ :=
  ![φ, partialX φ, (fun z => partialY φ z * z.2), partialX (partialX φ),
    (fun z => partialY (partialX φ) z * z.2),
    (fun z => partialY (partialY φ) z * z.2^2 + partialY φ z * z.2)]

theorem physicalTestPullback_jet (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin 6) :
    spatialTestJet (physicalTestPullback φ) i =
      physicalTestPullback (physicalTestWeightedJet φ i) := by
  fin_cases i
  · rfl
  · exact physicalTestPullback_partialX φ hφ
  · exact physicalTestPullback_partialY φ hφ
  · change partialX (partialX (physicalTestPullback φ)) = _
    rw [physicalTestPullback_partialX φ hφ, physicalTestPullback_partialX _ (smooth_partialX φ hφ)]
    rfl
  · change partialY (partialX (physicalTestPullback φ)) = _
    rw [physicalTestPullback_partialX φ hφ, physicalTestPullback_partialY _ (smooth_partialX φ hφ)]
    rfl
  · exact physicalTestPullback_partialYY φ hφ

theorem physicalTestWeightedJet_properties (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 6) :
    Continuous (physicalTestWeightedJet φ i) ∧ HasCompactSupport (physicalTestWeightedJet φ i) := by
  have hSmooth (j : Fin 6) := (spatialTestJet_smooth φ hφ j).continuous
  have hSupport (j : Fin 6) := spatialTestJet_compact φ hc j
  fin_cases i
  · exact ⟨hSmooth 0, hSupport 0⟩
  · exact ⟨hSmooth 1, hSupport 1⟩
  · exact ⟨(hSmooth 2).mul continuous_snd, (hSupport 2).mul_right⟩
  · exact ⟨hSmooth 3, hSupport 3⟩
  · exact ⟨(hSmooth 4).mul continuous_snd, (hSupport 4).mul_right⟩
  · exact ⟨((hSmooth 5).mul (continuous_snd.pow 2)).add ((hSmooth 2).mul continuous_snd),
      ((hSupport 5).mul_right).add ((hSupport 2).mul_right)⟩

/-- Supports in physical coordinates give bounded log jets even when the
pullback itself need not vanish near negative infinity. -/
theorem physicalTestPullback_jet_bound (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, |spatialTestJet (physicalTestPullback φ) i z| ≤ B := by
  have h (i : Fin 6) := physicalTestWeightedJet_properties φ hφ hc i
  choose b hb using fun i => (h i).1.bounded_above_of_compact_support (h i).2
  refine ⟨∑ i, b i, Finset.sum_nonneg (fun i _ => (norm_nonneg _).trans (hb i (0,0))), ?_⟩
  intro i z
  rw [physicalTestPullback_jet φ hφ i]
  exact ((Real.norm_eq_abs _).ge.trans (hb i (z.1, Real.exp z.2))).trans
    (Finset.single_le_sum (fun j _ => (norm_nonneg _).trans (hb j (0,0))) (Finset.mem_univ _))

end
end LSV.Heston

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

/-- Removal of compact cutoffs when the genuine test jets are bounded.
The same occupation controls the unbounded Borel generator and all cutoff errors. -/
theorem bounded_jet_past_test_zero
    (c : PlanarCoefficientField) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : 0 ≤ B) (hjet : ∀ i z, |spatialTestJet φ i z| ≤ B)
    (T : ℝ) (hT : 0 ≤ T) (P : ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ))
    (hcoeff : ∀ i, Integrable (c.generatorVector i)
      ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT P)
        (planarPathMarginal_continuous T hT P)))
    (hcompact : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Martingale (c.pathGeneratorCompensated ψ T hT) (planarNaturalPathFiltration T)
        (P : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (F : C(Icc (0 : ℝ) T, ℝ × ℝ) →ᵇ ℝ) (hpast : PlanarPathPast s F) :
    (∫ u, F u * (c.pathGeneratorCompensated φ T hT t u-c.pathGeneratorCompensated φ T hT s u)
      ∂(P : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))) = 0 := by
  let μ := (P : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))
  let occ := (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT P)
    (planarPathMarginal_continuous T hT P)
  let ψ := fun n => spatialCutoffTest n φ
  have hψ (n : ℕ) := spatialCutoffTest_smooth n φ hφ
  obtain ⟨D,hD,hψB⟩ := spatialCutoffTest_uniform_jet_bound φ hφ B hB hjet
  have hDom (χ : ℝ × ℝ → ℝ) (M : ℝ) (hM : ∀ i z, |spatialTestJet χ i z| ≤ M)
      (w : ℝ × (ℝ × ℝ)) : ‖c.generator χ w‖ ≤ ∑ i : Fin 5, |c.generatorVector i w| * M := by
    rw [Real.norm_eq_abs]
    dsimp [PlanarCoefficientField.generator, spatialLinearGenerator]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    change |spatialTestJet χ i.succ w.2 * c.generatorVector i w| ≤ _
    rw [mul_comm, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM i.succ w.2) (abs_nonneg _)
  have hDomInt (M : ℝ) : Integrable (fun w => ∑ i : Fin 5, |c.generatorVector i w| * M) occ :=
    integrable_finsetSum _ (fun i _ => (hcoeff i).abs.mul_const M)
  have hI : Integrable (c.generator φ) occ :=
    (hDomInt B).mono' (c.generator_measurable φ hφ).aestronglyMeasurable
      (ae_of_all _ (hDom φ B hjet))
  have hIn (n : ℕ) : Integrable (c.generator (ψ n)) occ :=
    (hDomInt D).mono' (c.generator_measurable _ (hψ n)).aestronglyMeasurable
      (ae_of_all _ (hDom _ D (hψB n)))
  have hL1 : Tendsto (fun n => ∫ w, |c.generator (ψ n) w-c.generator φ w| ∂occ) atTop (𝓝 0) := by
    rw [← integral_zero (α := ℝ × (ℝ × ℝ)) (μ := occ) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun w => (∑ i : Fin 5, |c.generatorVector i w| * D) +
        (∑ i : Fin 5, |c.generatorVector i w| * B))
    · exact Eventually.of_forall (fun n => ((hIn n).sub hI).abs.aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => ae_of_all _ (fun w => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := hDom (ψ n) D (hψB n) w
        have h2 := hDom φ B hjet w
        rw [Real.norm_eq_abs] at h1 h2
        exact (abs_sub _ _).trans (add_le_add h1 h2)))
    · exact (hDomInt D).add (hDomInt B)
    · refine ae_of_all _ (fun w => ?_)
      have he : ∀ᶠ n in atTop, ∀ i : Fin 5,
          spatialTestJet (ψ n) i.succ w.2 = spatialTestJet φ i.succ w.2 :=
        Filter.eventually_all.mpr (fun i => spatialCutoffTest_jet_eventuallyEq φ i.succ w.2)
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp only [PlanarCoefficientField.generator, spatialLinearGenerator, spatialDifferentialJet, hn,
        sub_self, abs_zero]
  let obs := fun (χ : ℝ × ℝ → ℝ) (u : C(Icc (0 : ℝ) T, ℝ × ℝ)) =>
    F u * (χ (u t)-χ (u s)-planarPathCoefficientIntegral (c.generator χ) T hT t u+
      planarPathCoefficientIntegral (c.generator χ) T hT s u)
  have hv (r : Icc (0 : ℝ) T) : Tendsto
      (fun n => ∫ u, F u * ψ n (u r) ∂μ) atTop (𝓝 (∫ u, F u * φ (u r) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => ‖F‖ * D)
    · exact Eventually.of_forall (fun n => (F.continuous.measurable.mul
        ((hψ n).continuous.measurable.comp (ContinuousMap.measurable_eval r))).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => ae_of_all _ (fun u => by
        rw [norm_mul, Real.norm_eq_abs (ψ n (u r))]
        exact mul_le_mul (F.norm_coe_le_norm u) (hψB n 0 (u r)) (abs_nonneg _) (norm_nonneg _)))
    · exact integrable_const _
    · refine ae_of_all _ (fun u => tendsto_const_nhds.congr' ?_)
      filter_upwards [spatialCutoffTest_jet_eventuallyEq φ 0 (u r)] with n hn
      exact congrArg (fun x => F u * x) hn.symm
  have hg (r : Icc (0 : ℝ) T) : Tendsto
      (fun n => ∫ u, F u * planarPathCoefficientIntegral (c.generator (ψ n)) T hT r u ∂μ)
      atTop (𝓝 (∫ u, F u * planarPathCoefficientIntegral (c.generator φ) T hT r u ∂μ)) := by
    have hi (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχI : Integrable (c.generator χ) occ) :
        Integrable (fun u => F u * planarPathCoefficientIntegral (c.generator χ) T hT r u) μ :=
      (planarPathOccupation_primitive_L1_bound T hT P _ (c.generator_measurable χ hχ) hχI r).1.bdd_mul
        F.continuous.measurable.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hL1.const_mul ‖F‖)
    intro n
    rw [Real.norm_eq_abs, ← integral_sub (hi (ψ n) (hψ n) (hIn n)) (hi φ hφ hI)]
    simp_rw [← mul_sub]
    exact planarPathOccupation_observation_error T hT P _ _ (c.generator_measurable _ (hψ n))
      (c.generator_measurable _ hφ) (hIn n) hI F r
  have hsplit (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχI : Integrable (c.generator χ) occ)
      (R : ℝ) (hχB : ∀ z, |χ z| ≤ R) :
      (∫ u, obs χ u ∂μ) = (∫ u, F u * χ (u t) ∂μ) - (∫ u, F u * χ (u s) ∂μ) -
        (∫ u, F u * planarPathCoefficientIntegral (c.generator χ) T hT t u ∂μ) +
        (∫ u, F u * planarPathCoefficientIntegral (c.generator χ) T hT s u ∂μ) := by
    have hi (r : Icc (0 : ℝ) T) : Integrable (fun u => F u * χ (u r)) μ := by
      have hb : ∀ᵐ u ∂μ, ‖χ (u r)‖ ≤ R := ae_of_all _ (fun u => by rw [Real.norm_eq_abs]; exact hχB _)
      have hm : AEStronglyMeasurable (fun u => χ (u r)) μ :=
        (hχ.continuous.measurable.comp (ContinuousMap.measurable_eval r)).aestronglyMeasurable
      exact ((integrable_const R).mono' hm hb).bdd_mul
        F.continuous.measurable.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
    have hj (r : Icc (0 : ℝ) T) : Integrable
        (fun u => F u * planarPathCoefficientIntegral (c.generator χ) T hT r u) μ :=
      (planarPathOccupation_primitive_L1_bound T hT P _ (c.generator_measurable χ hχ) hχI r).1.bdd_mul
        F.continuous.measurable.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
    simp only [obs, mul_sub, mul_add]
    exact (integral_add (((hi t).sub (hi s)).sub (hj t)) (hj s)).trans (by
      congr 1
      exact (integral_sub ((hi t).sub (hi s)) (hj t)).trans (by
        congr 1
        exact integral_sub (hi t) (hi s)))
  have hlim : Tendsto (fun n => ∫ u, obs (ψ n) u ∂μ) atTop (𝓝 (∫ u, obs φ u ∂μ)) := by
    rw [hsplit φ hφ hI B (hjet 0)]
    exact ((((hv t).sub (hv s)).sub (hg t)).add (hg s)).congr'
      (Eventually.of_forall (fun n => (hsplit (ψ n) (hψ n) (hIn n) D (hψB n 0)).symm))
  have hzero (n : ℕ) : (∫ u, obs (ψ n) u ∂μ) = 0 := by
    have hz := martingale_bounded_past_increment_integral_zero μ
      (planarNaturalPathFiltration T) _ (hcompact _ (hψ n) (spatialCutoffTest_compact n φ))
      s t hst F (planarPathPast_stronglyMeasurable s F F.continuous hpast) ‖F‖ F.norm_coe_le_norm
    convert hz using 1
    congr 1
    funext u
    dsimp [obs, PlanarCoefficientField.pathGeneratorCompensated]
    ring
  have hz : (∫ u, obs φ u ∂μ) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hzero n).symm)))
  convert hz using 1
  congr 1
  funext u
  dsimp [obs, PlanarCoefficientField.pathGeneratorCompensated]
  ring

end
end LSV.Heston

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace LSV.Heston

noncomputable section

open HestonPreparation CommonDensityPathLimit OriginalLSVCoefficientValues

/-- Physical generator evaluated at the log state of the nth approximant. -/
def physicalApproximationGenerator (A : LocalVariance) (P : CIRParameters)
    (n : ℕ) (p : ℝ × (ℝ × ℝ) → ℝ) (φ : ℝ × ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let v := effectiveVariance A P p w
  let B := physicalFactorVariance P n w
  v * (physicalTestPullback (partialX (partialX φ)) w.2-physicalTestPullback (partialX φ) w.2)/2 +
    P.rho * Real.sqrt v * Real.sqrt B * physicalTestPullback (partialY (partialX φ)) w.2 +
    B * physicalTestPullback (partialY (partialY φ)) w.2/2 +
    physicalFactorDrift P w * physicalTestPullback (partialY φ) w.2

theorem regularized_physical_generator_pullback
    (A : LocalVariance) (P : CIRParameters) (n : ℕ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (w : ℝ × (ℝ × ℝ)) :
    (regularized_coefficients A P n).wholeSpaceGenerator p (physicalTestPullback φ) w =
      physicalApproximationGenerator A P n p φ w := by
  let v := effectiveVariance A P p w
  let y := Real.exp w.2.2
  let η := regularizedEta P.xi (epsilon n) y
  let b := regularizedDrift P.kappa P.theta P.xi (epsilon n) y
  have hy : 0 < y := Real.exp_pos _
  have hη : 0 < η := regularized_eta_positive _ _ _ P.xi_pos (epsilon_pos n) hy
  have hsq : η^2 = etaSq P.xi (epsilon n) y := regularized_eta_square _ _ _ (epsilon_pos n) hy
  have hyB : physicalFactorVariance P n w = η^2*y^2 := by
    rw [hsq]
    change P.xi^2*y^2/(y+epsilon n) = P.xi^2/(y+epsilon n)*y^2
    ring
  have hsqrt : Real.sqrt (physicalFactorVariance P n w) = η*y := by
    rw [hyB, ← mul_pow, Real.sqrt_sq (mul_nonneg hη.le hy.le)]
  rw [wholeSpaceGenerator, physicalTestPullback_partialX φ hφ,
    physicalTestPullback_partialX _ (smooth_partialX φ hφ),
    physicalTestPullback_partialY _ (smooth_partialX φ hφ),
    physicalTestPullback_partialYY φ hφ, physicalTestPullback_partialY φ hφ]
  change v * _ / 2 + (P.rho*η*Real.sqrt v) *
    (physicalTestPullback (partialY (partialX φ)) w.2*y) + η^2 * _ / 2 +
      b * (physicalTestPullback (partialY φ) w.2*y) =
    physicalApproximationGenerator A P n p φ w
  unfold physicalApproximationGenerator
  change _ = v * _ / 2 + P.rho * Real.sqrt v *
    Real.sqrt (physicalFactorVariance P n w) * _ + physicalFactorVariance P n w * _ / 2 +
    (P.kappa*(P.theta-y)) * _
  rw [hsqrt, hyB, hsq]
  have hb : b = logDrift P.kappa P.theta P.xi (epsilon n) y := by
    dsimp [b, regularizedDrift, logDrift, etaSq]
    field_simp [(add_pos hy (epsilon_pos n)).ne']
  rw [hb]
  linear_combination factor_generator_chain P.kappa P.theta P.xi (epsilon n) y
    (physicalTestPullback (partialY φ) w.2) (physicalTestPullback (partialY (partialY φ)) w.2) hy

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))}

namespace CommonDensityPathLimit

def logApproximationLaw (C : CommonDensityPathLimit A P μ hpos hprice) (n : ℕ) :
    ProbabilityMeasure (Path A.T) :=
  approximationPathLaw (g0_approximation_family A P μ hpos hprice (C.index n))

def physicalApproximationLaw (C : CommonDensityPathLimit A P μ hpos hprice) (n : ℕ) :
    ProbabilityMeasure (Path A.T) := (C.logApproximationLaw n).map physicalPath

def Gapprox (C : CommonDensityPathLimit A P μ hpos hprice) (n : ℕ)
    (φ : ℝ × ℝ → ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  physicalApproximationGenerator A P (C.index n) (C.approximationDensity n) φ

theorem approximation_occupation (C : CommonDensityPathLimit A P μ hpos hprice) (n : ℕ) :
    HestonPreparation.occupation A.T A.T_pos.le (C.logApproximationLaw n) =
      ((compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))).withDensity
        (fun w => ENNReal.ofReal (C.approximationDensity n w)) :=
  (g0_approximation_family A P μ hpos hprice (C.index n)).sde.covarianceLaw.occupation

end CommonDensityPathLimit

/-- The selected Heston approximation laws transport continuously to physical
paths and carry the genuine bounded past-test identities used in the limit. -/
theorem physical_approximation_martingales (C : CommonDensityPathLimit A P μ hpos hprice) :
    Tendsto C.physicalApproximationLaw atTop (𝓝 C.physicalLaw) ∧
    (∀ᵐ u ∂(C.physicalLaw : Measure (Path A.T)), ∀ t, 0 < (u t).2) ∧
    ∀ n : ℕ, ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ s t : Icc (0 : ℝ) A.T, s ≤ t → ∀ F : Path A.T →ᵇℝ, PlanarPathPast s F →
      (∫ u, F (physicalPath u) *
        (φ (physicalPath u t)-φ (physicalPath u s) -
          planarPathCoefficientIntegral (C.Gapprox n φ) A.T A.T_pos.le t u +
          planarPathCoefficientIntegral (C.Gapprox n φ) A.T A.T_pos.le s u)
        ∂(C.logApproximationLaw n : Measure (Path A.T))) = 0 := by
  refine ⟨ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ C.path_convergence physicalPath_continuous,
    physicalPath_map_positive A.T C.pathLaw,?_⟩
  intro n φ hφ hφc s t hst F hF
  let G := g0_approximation_family A P μ hpos hprice (C.index n)
  let c := G.curve.originalPathField G.fluxes
  let Q := C.logApproximationLaw n
  let ψ := physicalTestPullback φ
  have hψ := physicalTestPullback_smooth φ hφ
  obtain ⟨B,hB,hψB⟩ := physicalTestPullback_jet_bound φ hφ hφc
  let J : Path A.T →ᵇℝ := F.compContinuous ⟨physicalPath,physicalPath_continuous⟩
  have hJ : PlanarPathPast s J := by
    intro u v huv
    exact hF (physicalPath u) (physicalPath v) (fun r hr => congrArg physicalState (huv r hr))
  have hk : narrowContinuousKernel (planarPathMarginal A.T A.T_pos.le Q)
      (planarPathMarginal_continuous A.T A.T_pos.le Q) =ᵐ[compactTimeMeasure A.T]
        narrowContinuousKernel G.curve.law G.curve.continuous := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))] with r hr
    exact congrArg (fun law : ProbabilityMeasure (ℝ × ℝ) => (law : Measure (ℝ × ℝ)))
      (G.sde.covarianceLaw.marginals ⟨r,hr⟩)
  have hc (i : Fin 5) : Integrable (c.generatorVector i) (HestonPreparation.occupation A.T A.T_pos.le Q) := by
    unfold HestonPreparation.occupation
    rw [Measure.compProd_congr hk]
    have h := G.curve.generatorCoefficientVector_integrable_occupation G.fluxes
    fin_cases i
    · exact (h 0).neg.div_const 2
    · exact h 3
    · exact (h 0).div_const 2
    · exact h 1
    · exact (h 2).div_const 2
  have he : c.generator ψ = C.Gapprox n φ := by
    funext w
    rw [G.curve.originalPathField_generator_eq G.fluxes ψ]
    exact regularized_physical_generator_pullback A P (C.index n) G.curve.density φ hφ w
  have hz := bounded_jet_past_test_zero c ψ hψ B hB hψB A.T A.T_pos.le Q hc
    G.sde.covarianceLaw.generator_martingales s t hst J hJ
  simp only [PlanarCoefficientField.pathGeneratorCompensated, he] at hz
  convert hz using 1
  congr 1
  funext u
  change F (physicalPath u) * _ = F (physicalPath u) * _
  simp only [ψ, physicalTestPullback, physicalPath_apply]
  ring

end
end LSV.Heston
