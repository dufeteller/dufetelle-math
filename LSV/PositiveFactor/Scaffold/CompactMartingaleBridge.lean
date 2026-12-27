/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.GeneralPhysicalField
import LSV.PositiveFactor.Scaffold.PhysicalCommonLaw
import LSV.Heston.Model.PhysicalTestFunctions

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- The pullback chain rule for the general approximation. No derivative
of a coefficient occurs. Here eta is the nonnegative log diffusion and
b_log=mu/y-eta²/2. All fields are evaluated on the log cylinder. -/
theorem positive_pullback_generator
    (A η μ ρ : PositiveSpaceTime → ℝ)
    (hA : Measurable A) (hη : Measurable η) (hμ : Measurable μ) (hρ : Measurable ρ)
    (hη0 : ∀ w, 0 ≤ η w) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (w : PositiveSpaceTime) :
    let y := fun w : PositiveSpaceTime => Real.exp w.2.2
    let b := fun w => μ w/y w-η w^2/2
    let B := fun w => η w^2*y w^2
    let c := positivePhysicalField A (fun w => η w^2) b ρ hA (hη.pow_const 2)
      ((hμ.div measurable_snd.snd.exp).sub ((hη.pow_const 2).div_const 2)) hρ
    c.generator (physicalTestPullback φ) w = positiveGenerator A B
      (fun w => ρ w*Real.sqrt (A w)*Real.sqrt (B w)) μ φ w := by
  dsimp only
  rw [PlanarCoefficientField.generator_formula,physicalTestPullback_partialX φ hφ,
    physicalTestPullback_partialX _ (smooth_partialX φ hφ),
    physicalTestPullback_partialY _ (smooth_partialX φ hφ),
    physicalTestPullback_partialYY φ hφ,physicalTestPullback_partialY φ hφ]
  simp only [positivePhysicalField,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,Fin.succ_zero_eq_one,
    physicalTestPullback,positiveGenerator]
  rw [Real.sqrt_sq (hη0 w)]
  have he := positive_log_generator_chain (A w) (ρ w) (Real.exp w.2.2) (η w) (μ w)
    (partialX φ (w.2.1,Real.exp w.2.2)) (partialX (partialX φ) (w.2.1,Real.exp w.2.2))
    (partialY (partialX φ) (w.2.1,Real.exp w.2.2)) (partialY φ (w.2.1,Real.exp w.2.2))
    (partialY (partialY φ) (w.2.1,Real.exp w.2.2)) (Real.exp_pos _) (hη0 w)
  -- The only difference from the preceding algebraic identity is order of summands.
  linear_combination he

/-- The bounded-jet localization of G0 permits a physical compact test whose
pullback is NOT compactly supported in the log coordinate. -/
theorem positive_approximation_observation (T : ℝ) (hT : 0 ≤ T)
    (Q : ProbabilityMeasure (PositivePath T)) (c : PlanarCoefficientField)
    (hcoeff : ∀ i, Integrable (c.generatorVector i) (occupation T hT Q))
    (hcompact : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Martingale (c.pathGeneratorCompensated ψ T hT) (planarNaturalPathFiltration T)
        (Q : Measure (PositivePath T)))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (f : PositiveSpaceTime → ℝ) (hf : c.generator (physicalTestPullback φ) = f)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) (F : PositivePath T →ᵇℝ) (hF : PlanarPathPast s F) :
    (∫ u, F (physicalPath u)*(φ (physicalPath u t)-φ (physicalPath u s)-
      planarPathCoefficientIntegral f T hT t u+planarPathCoefficientIntegral f T hT s u)
      ∂(Q : Measure (PositivePath T))) = 0 := by
  let ψ := physicalTestPullback φ
  obtain ⟨B,hB,hψB⟩ := physicalTestPullback_jet_bound φ hφ hc
  let J : PositivePath T →ᵇℝ := F.compContinuous ⟨physicalPath,physicalPath_continuous⟩
  have hJ : PlanarPathPast s J := by
    intro u v huv
    exact hF (physicalPath u) (physicalPath v) (fun r hr => congrArg physicalState (huv r hr))
  have hz := bounded_jet_past_test_zero c ψ (physicalTestPullback_smooth φ hφ) B hB hψB
    T hT Q hcoeff hcompact s t hst J hJ
  change c.generator ψ = f at hf
  simp only [PlanarCoefficientField.pathGeneratorCompensated,hf] at hz
  convert hz using 1
  congr 1
  funext u
  change F (physicalPath u)*_ = F (physicalPath u)*_
  simp only [ψ,physicalTestPullback,physicalPath_apply]
  ring

/-- Pass to the compact-test martingale problem on the physical image of
C.pathLaw. The hypotheses hflux and hz concern precisely C.index. -/
theorem positive_limit_compact_problem {T : ℝ} {hT : 0 < T}
    {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
    {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}
    (C : PositiveCommonLimit T hT Qn pn μlog q) (c : PlanarCoefficientField)
    (hD : ∀ i, Integrable (c.drift i) (occupation T hT.le C.physicalLaw))
    (hC : ∀ i, Integrable (c.covariance i) (occupation T hT.le C.physicalLaw))
    (hpnm : ∀ n, Measurable (pn (C.index n))) (hpn0 : ∀ n w, 0 ≤ pn (C.index n) w)
    (hpni : ∀ n, Integrable (pn (C.index n)) (positiveCylinder T))
    (hoccn : ∀ n, positivePathOccupation T hT.le (Qn (C.index n)) =
      (positiveCylinder T).withDensity (fun w => ENNReal.ofReal (pn (C.index n) w)))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (fn : ℕ → PositiveSpaceTime → ℝ) (hfnm : ∀ n, Measurable (fn n))
    (hflux : FluxConvergesL1 T (fun n w => fn n w*pn (C.index n) w)
      (fun w => c.generator φ (spaceTimeExp w)*C.density w))
    (hz : ∀ n (s t : Icc (0 : ℝ) T), s ≤ t → ∀ F : PositivePath T →ᵇℝ, PlanarPathPast s F →
      (∫ u, F (physicalPath u)*(φ (physicalPath u t)-φ (physicalPath u s)-
        planarPathCoefficientIntegral (fn n) T hT.le t u+
        planarPathCoefficientIntegral (fn n) T hT.le s u)
        ∂(Qn (C.index n) : Measure (PositivePath T))) = 0) :
    Martingale (c.pathGeneratorCompensated φ T hT.le) (planarNaturalPathFiltration T)
      (C.physicalLaw : Measure (PositivePath T)) := by
  let f := c.generator φ ∘ spaceTimeExp
  have hG := compact_generator_integrable c _ hD hC φ hφ hc
  obtain ⟨B,hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hb (z : ℝ × ℝ) : |φ z| ≤ B := by simpa only [Real.norm_eq_abs] using hB z
  apply c.pathGeneratorCompensated_martingale_of_occupation_past_tests φ hφ B hb T hT.le C.physicalLaw hG
  intro s t hst F hpast
  let ψ : (ℝ × ℝ) →ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (physicalTestPullback φ) (physicalTestPullback_smooth φ hφ).continuous B
    (fun z => by simpa only [Real.norm_eq_abs,physicalTestPullback] using hb (z.1,Real.exp z.2))
  let J : PositivePath T →ᵇℝ := F.compContinuous ⟨physicalPath,physicalPath_continuous⟩
  have hm : Measurable f := (c.generator_measurable φ hφ).comp spaceTimeExp_measurable
  have hp : FluxConvergesL1 T (fun n => pn (C.index n)) C.density :=
    ⟨C.integrable,hpni,C.strong_density⟩
  have hzero (n : ℕ) : (∫ u, positiveObservation T hT.le ψ J s t (fn n) u
      ∂(Qn (C.index n) : Measure (PositivePath T))) = 0 := by
    exact hz n s t hst F hpast
  have hlim := positive_borel_observation_limit T hT.le (fun n => Qn (C.index n)) C.pathLaw
    C.path_convergence (fun n => pn (C.index n)) C.density C.measurable hpnm C.nonnegative hpn0
    hp C.occupation hoccn ψ J s t fn f hm hfnm hflux hzero
  have hobs : Measurable (fun u : PositivePath T => F u *
      (c.pathGeneratorCompensated φ T hT.le t u-c.pathGeneratorCompensated φ T hT.le s u)) :=
    F.continuous.measurable.mul ((c.pathGeneratorCompensated_measurable φ hφ T hT.le t).sub
      (c.pathGeneratorCompensated_measurable φ hφ T hT.le s))
  change (∫ u, F u*(c.pathGeneratorCompensated φ T hT.le t u-
      c.pathGeneratorCompensated φ T hT.le s u)
      ∂((C.pathLaw : Measure (PositivePath T)).map physicalPath)) = 0
  rw [integral_map_of_stronglyMeasurable physicalPath_continuous.measurable hobs.stronglyMeasurable]
  convert hlim using 1
  congr 1
  funext u
  change F (physicalPath u)*_ = F (physicalPath u)*_
  have hI (r : ℝ) :
      planarPathCoefficientIntegral (c.generator φ) T hT.le r (physicalPath u) =
        planarPathCoefficientIntegral f T hT.le r u := by
    rfl
  simp only [PlanarCoefficientField.pathGeneratorCompensated, ψ,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, physicalTestPullback, physicalPath_apply, hI]
  ring

end
end LSV.PositiveFactor.Scaffold
