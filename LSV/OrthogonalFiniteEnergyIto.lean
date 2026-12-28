/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedCrossCompensatorLimit
import LSV.LocalizedElementaryCrossCompensator
import LSV.LocalizedItoCompletion
import LSV.StrongExistence.BrownianProductMartingale

/-! Orthogonality under the uniform-grid Itô completion. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false

namespace LSV
namespace OriginalLSVCoefficientValues

private theorem product_martingale_of_L2_approximation
    {Ω T : Type*} [MeasurableSpace Ω] [Preorder T]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration T (inferInstance : MeasurableSpace Ω)}
    {J K : T → Ω → ℝ} (hJa : StronglyAdapted ℱ J) (hKa : StronglyAdapted ℱ K)
    (hJ₂ : ∀ t, MemLp (J t) 2 μ) (hK₂ : ∀ t, MemLp (K t) 2 μ)
    (X Y : ℕ → T → Ω → ℝ)
    (hX : ∀ n t, MemLp (X n t) 2 μ) (hY : ∀ n t, MemLp (Y n t) 2 μ)
    (hXY : ∀ n, Martingale (fun t ω => X n t ω * Y n t ω) ℱ μ)
    (hXJ : ∀ t, Tendsto (fun n => ∫ ω, (X n t ω - J t ω)^2 ∂μ) atTop (𝓝 0))
    (hYK : ∀ t, Tendsto (fun n => ∫ ω, (Y n t ω - K t ω)^2 ∂μ) atTop (𝓝 0)) :
    Martingale (fun t ω => J t ω * K t ω) ℱ μ := by
  obtain ⟨R, hRM, hRe, _⟩ := martingale_representative_of_L1_limit μ ℱ
    (fun n t ω => X n t ω * Y n t ω) hXY (fun t ω => J t ω * K t ω)
    (fun t => (hJ₂ t).integrable_mul (hK₂ t)) fun t => by
      simpa only [Real.norm_eq_abs] using L2_limits_product_L1 μ (fun n => X n t)
        (fun n => Y n t) (J t) (K t) (fun n => hX n t) (fun n => hY n t)
        (hJ₂ t) (hK₂ t) (hXJ t) (hYK t)
  exact hRM.congr (fun t => (hJa t).mul (hKa t)) (fun t => hRe t)

/-- When the product of the square-integrable drivers is a martingale,
the same holds for the bounded-integrand Itô integrals on their common
deterministic grids and in the completed limit. -/
theorem IsUniformGridItoIntegral.product_martingale_of_driver_product
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W Z : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsUniformGridItoIntegral hT.le μ ℱ Z G K)
    (hJa : StronglyAdapted ℱ J) (hKa : StronglyAdapted ℱ K)
    (hW : Martingale W ℱ μ) (hZ : Martingale Z ℱ μ)
    (hWZ : Martingale (fun t ω => W t ω * Z t ω) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hZ₂ : ∀ t, MemLp (Z t) 2 μ) :
    Martingale (fun t ω => J t ω * K t ω) ℱ μ := by
  obtain ⟨H, CH, _, hHa, hHb, _, hHJ⟩ := hJ.approximation
  obtain ⟨Q, CQ, _, hQa, hQb, _, hQK⟩ := hK.approximation
  let grid := d.scalarNormalizationGrid hT.le
  let X := fun n => elementaryMartingaleProcess W (grid n) (H n) (n+1)
  let Y := fun n => elementaryMartingaleProcess Z (grid n) (Q n) (n+1)
  have hX (n t) : MemLp (X n t) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW₂
    (grid n) (H n) (n+1) (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable)
    (CH n) (fun k _ => hHb n k) t
  have hY (n t) : MemLp (Y n t) 2 μ := elementaryMartingaleProcess_memLp_two μ Z hZ₂
    (grid n) (Q n) (n+1) (fun k _ => ((hQa n k).mono (ℱ.le _)).aestronglyMeasurable)
    (CQ n) (fun k _ => hQb n k) t
  have hZero : Martingale (fun t ω => W t ω * Z t ω - (0 : ℝ)) ℱ μ := by
    simpa only [sub_zero] using hWZ
  refine product_martingale_of_L2_approximation hJa hKa hJ.integral_memLp hK.integral_memLp
    X Y hX hY ?_ hHJ hQK
  intro n
  have h := elementaryMartingaleProcess_product_compensated μ ℱ W Z (fun _ _ => 0)
    hW hZ hZero hW₂ hZ₂ (grid n) (d.scalarNormalizationGrid_monotone hT n)
    (H n) (Q n) (hHa n) (hQa n) (CH n) (CQ n) (hHb n) (hQb n) (n+1)
  simpa only [X, Y, elementaryIntegralCrossCompensator, sub_self, mul_zero,
    Finset.sum_const_zero, sub_zero] using h

/-- Finite-energy completion preserves the product martingale property
for two orthogonal drivers. No boundedness of the limiting integrands
or fourth moments of their stochastic integrals are required. -/
theorem IsFiniteEnergyItoIntegral.product_martingale_of_driver_product
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W Z : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ Z G K)
    (hJa : StronglyAdapted ℱ J) (hKa : StronglyAdapted ℱ K)
    (hW : Martingale W ℱ μ) (hZ : Martingale Z ℱ μ)
    (hWZ : Martingale (fun t ω => W t ω * Z t ω) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hZ₂ : ∀ t, MemLp (Z t) 2 μ) :
    Martingale (fun t ω => J t ω * K t ω) ℱ μ := by
  obtain ⟨_, X, hX, hXa, _, hXJ⟩ := hJ.approximation
  obtain ⟨_, Y, hY, hYa, _, hYK⟩ := hK.approximation
  exact product_martingale_of_L2_approximation hJa hKa hJ.integral_memLp hK.integral_memLp
    X Y (fun n => (hX n).integral_memLp) (fun n => (hY n).integral_memLp)
    (fun n => (hX n).product_martingale_of_driver_product (hT := hT)
      (hY n) (hXa n) (hYa n) hW hZ hWZ hW₂ hZ₂) hXJ hYK

/-- The Brownian product-increment law provides the mixed driver
martingale needed to pass orthogonality to the finite-energy integrals. -/
theorem IsFiniteEnergyItoIntegral.product_martingale_of_brownian_pair
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W Z : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ Z G K)
    (hJa : StronglyAdapted ℱ J) (hKa : StronglyAdapted ℱ K)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hZ : FiniteHorizonBrownian d.T hT.le μ ℱ Z)
    (hJoint : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let X := fun ω => (W t ω - W s ω, Z t ω - Z s ω)
      let v : ℝ≥0 := ⟨t.1-s.1, sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
        HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ) :
    Martingale (fun t ω => J t ω * K t ω) ℱ μ :=
  hJ.product_martingale_of_driver_product (hT := hT) hK hJa hKa hW.martingale hZ.martingale
    (brownian_product_martingale_of_vector_increments μ ℱ W Z hW hZ hJoint)
    hW.memLp_two hZ.memLp_two

end OriginalLSVCoefficientValues
end LSV
