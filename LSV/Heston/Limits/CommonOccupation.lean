/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.PathTightness
import LSV.Heston.Limits.DensityCompactness
import LSV.Heston.Approximation.ScalarMarginal
import LSV.NarrowStrongDensityIdentification
import LSV.Classical.OriginalGlobalOccupation

/-! Identification of a common path law, occupation density and scalar marginal. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

/-- The selected Heston approximation limits share one path law and one
density. The scalar price law is the Itô law from A4. -/
structure CommonDensityPathLimit
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) where
  pathLaw : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ × ℝ)
  index : ℕ → ℕ
  strict_index : StrictMono index
  path_convergence : Tendsto (fun n => approximationPathLaw
    (g0_approximation_family A P μ hpos hprice (index n))) atTop (𝓝 pathLaw)
  initial : pathLaw.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = logInitialLaw μ
  density : ℝ × (ℝ × ℝ) → ℝ
  measurable : Measurable density
  nonnegative : ∀ w, 0 ≤ density w
  integrable : Integrable density ((compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)))
  unit_slices : ∀ᵐ t ∂compactTimeMeasure A.T, (∫ z, density (t,z)) = 1
  strong_density : Tendsto (fun n => ∫ w,
    |(g0_approximation_family A P μ hpos hprice (index n)).curve.density w-density w|
      ∂(compactTimeMeasure A.T).prod volume) atTop (𝓝 0)
  ae_density : ∀ᵐ w ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)),
    Tendsto (fun n => (g0_approximation_family A P μ hpos hprice (index n)).curve.density w)
      atTop (𝓝 (density w))
  marginal_convergence : ∀ t : Icc (0 : ℝ) A.T,
    Tendsto (fun n => (g0_approximation_family A P μ hpos hprice (index n)).curve.law t)
      atTop (𝓝 (planarPathMarginal A.T A.T_pos.le pathLaw t))
  density_slices : ∀ᵐ t ∂compactTimeMeasure A.T,
    (planarPathMarginal A.T A.T_pos.le pathLaw t : Measure (ℝ × ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (density (t,z)))
  occupation : (compactTimeMeasure A.T) ⊗ₘ
      narrowContinuousKernel (planarPathMarginal A.T A.T_pos.le pathLaw)
        (planarPathMarginal_continuous A.T A.T_pos.le pathLaw) =
      ((compactTimeMeasure A.T).prod volume).withDensity (fun w => ENNReal.ofReal (density w))
  scalarPathLaw : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ)
  scalarBrownian : Icc (0 : ℝ) A.T → C(Icc (0 : ℝ) A.T, ℝ) → ℝ
  scalar_brownian : FiniteHorizonBrownian A.T A.T_pos.le (scalarPathLaw : Measure _)
    (scalarNaturalPathFiltration A.T) scalarBrownian
  scalar_ito : (regularized_coefficients A P 0).IsScalarItoSolution A.T_pos.le
    (scalarPathLaw : Measure _) (scalarNaturalPathFiltration A.T) scalarBrownian id
  scalar_density : HasScalarScoreDensityCurve (scalarPathMarginal A.T A.T_pos.le scalarPathLaw) A.a A.T
  approximation_calibrated : ∀ n : ℕ, ∀ t : Icc (0 : ℝ) A.T,
    ((g0_approximation_family A P μ hpos hprice n).curve.law t).map Prod.fst =
      scalarPathMarginal A.T A.T_pos.le scalarPathLaw t
  calibrated : ∀ t : Icc (0 : ℝ) A.T,
    (planarPathMarginal A.T A.T_pos.le pathLaw t).map Prod.fst =
      scalarPathMarginal A.T A.T_pos.le scalarPathLaw t
  price_expectation : ∀ t : Icc (0 : ℝ) A.T,
    let q := scalarPathMarginal A.T A.T_pos.le scalarPathLaw t
    Integrable Real.exp (q : Measure ℝ) ∧
      (∫ x, Real.exp x ∂(q : Measure ℝ)) = ∫ z, Real.exp z.1 ∂(μ : Measure (ℝ × ℝ))

theorem common_density_path_limit
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    Nonempty (CommonDensityPathLimit A P μ hpos hprice) := by
  let G := g0_approximation_family A P μ hpos hprice
  obtain ⟨L,σ,p,hσ,hlim,hinit,hpm,hp0,hpi,hunit,hstrong,hae⟩ :=
    local_density_compactness A P μ hpos hprice hpositive hinverse
  obtain ⟨Q,W,hW,hIto,hscore,hq,hpriceExp⟩ :=
    common_scalar_marginal A P μ hpos hprice
  let q := planarPathMarginal A.T A.T_pos.le L
  let qn := fun n => (G (σ n)).curve.law
  let pn := fun n => (G (σ n)).curve.density
  have hn (t : Icc (0 : ℝ) A.T) : Tendsto (fun n => qn n t) atTop (𝓝 (q t)) := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => approximationPathLaw (G (σ n))) L hlim
      (f := fun u => u t) (by fun_prop)
    rw [← planarPathMarginal_of_mem A.T A.T_pos.le L t] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun n =>
      (planarPathMarginal_of_mem A.T A.T_pos.le (approximationPathLaw (G (σ n))) t).symm.trans
        ((G (σ n)).sde.covarianceLaw.marginals t))
  have hden : ∀ᵐ t ∂compactTimeMeasure A.T, (q t : Measure (ℝ × ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (p (t,z))) := by
    apply density_slices_of_narrow_and_spaceTime_L1 (compactTimeMeasure A.T) qn q pn p
      (fun n => (G (σ n)).curve.integrable) hpi
      (fun n => ae_of_all _ (G (σ n)).curve.nonnegative) (ae_of_all _ hp0)
      (fun n => (G (σ n)).curve.density_slices)
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=A.T))]
        with t ht
      exact hn ⟨t,ht⟩
    · exact hstrong
  have hcal (t : Icc (0 : ℝ) A.T) :
      (q t).map Prod.fst = scalarPathMarginal A.T A.T_pos.le Q t := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => qn n t) (q t) (hn t) continuous_fst
    have hh : Tendsto (fun _ : ℕ => scalarPathMarginal A.T A.T_pos.le Q t) atTop
        (𝓝 ((q t).map Prod.fst)) :=
      h.congr' (Eventually.of_forall (fun n => hq (σ n) t))
    exact tendsto_nhds_unique hh tendsto_const_nhds
  exact ⟨{
    pathLaw := L
    index := σ
    strict_index := hσ
    path_convergence := hlim
    initial := hinit
    density := p
    measurable := hpm
    nonnegative := hp0
    integrable := hpi
    unit_slices := hunit
    strong_density := hstrong
    ae_density := hae
    marginal_convergence := hn
    density_slices := hden
    occupation := continuous_curve_occupation_eq_density A.T q
      (planarPathMarginal_continuous A.T A.T_pos.le L) p hpm hden
    scalarPathLaw := Q
    scalarBrownian := W
    scalar_brownian := hW
    scalar_ito := hIto
    scalar_density := hscore
    approximation_calibrated := hq
    calibrated := hcal
    price_expectation := hpriceExp
  }⟩

end
end LSV.Heston
