/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedPriceComparison
import LSV.StrongExistence.SpecifiedTwoDriverEquation

/-!
# Joint localization of the two cash integrals in either Brownian convention
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.CIR
noncomputable section

open ProbabilityTheory OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

theorem cash_difference
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (c : TwoDriverScalarCoefficients) (hz : ∀ w, c.drift w = 0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t o => X o t)) (hYa : StronglyAdapted ℱ (fun t o => Y o t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ o, Continuous (B · o)) (hUc : ∀ o, Continuous (U · o))
    (hBU : Martingale (fun t o => B t o * U t o) ℱ μ)
    (hX : d.HasTwoDriverCoordinate hT.le c (fun z => exp z.1) μ ℱ X B U)
    (hY : d.HasTwoDriverCoordinate hT.le c (fun z => exp z.1) μ ℱ Y B U)
    (hinit : ∀ᵐ o ∂μ, X o ⟨0, le_rfl, hT.le⟩ = Y o ⟨0, le_rfl, hT.le⟩)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun o => (χ n o : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ o ∂μ, Monotone (χ · o))
    (hχe : ∀ᵐ o ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n o).val = d.T) :
    let a := fun (t : Icc (0 : ℝ) d.T) z => c.diffusion₁ (t.val,z)
    let b := fun (t : Icc (0 : ℝ) d.T) z => c.diffusion₂ (t.val,z)
    ∃ τ : ℕ → Ω → Icc (0 : ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun o => (τ n o : WithTop (Icc (0 : ℝ) d.T)))) ∧
      (∀ᵐ o ∂μ, Monotone (τ · o)) ∧ (∀ᵐ o ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n o).val = d.T) ∧
      (∀ n o, τ n o ≤ χ n o) ∧ ∀ n,
        let q := d.stoppedBracketDensity (fun s o =>
          let t := scalarTimeClamp d.T hT.le s
          (a t (X o t) - a t (Y o t))^2 + (b t (X o t) - b t (Y o t))^2) (τ n)
        let D := fun t o => Real.exp (X o (min t (τ n o))).1 - Real.exp (Y o (min t (τ n o))).1
        Measurable (fun w : Ω × ℝ => q w.2 w.1) ∧
          Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
          Martingale D ℱ μ ∧
          Martingale (fun t o => (D t o)^2 - d.bracketDensityPrimitive q t o) ℱ μ := by
  intro a b
  obtain ⟨J₁, K₁, hJ₁, hK₁, hE₁⟩ := hX
  obtain ⟨J₂, K₂, hJ₂, hK₂, hE₂⟩ := hY
  have ha (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t o => Z o t)) :
      IsStronglyProgressive ℱ (fun t o => a t (Z o t)) :=
    adapted_path_coefficient_progressive ℱ Z hZa _ c.diffusion₁_measurable
  have hb (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t o => Z o t)) :
      IsStronglyProgressive ℱ (fun t o => b t (Z o t)) :=
    adapted_path_coefficient_progressive ℱ Z hZa _ c.diffusion₂_measurable
  have hsa (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t o => Z o t)) :
      StronglyAdapted ℱ (fun t o => Real.exp (Z o t).1) :=
    fun t => (Real.continuous_exp.comp continuous_fst).comp_stronglyMeasurable (hZa t)
  have hsc (Z : Ω → VectorPath d.T) (o : Ω) : Continuous (fun t => Real.exp (Z o t).1) :=
    (Real.continuous_exp.comp continuous_fst).comp (Z o).continuous
  have hE : ∀ᵐ o ∂μ, ∀ t, Real.exp (X o t).1 - Real.exp (Y o t).1 =
      (J₁ o t - J₂ o t) + (K₁ o t - K₂ o t) := by
    filter_upwards [hE₁, hE₂, hinit] with o hx hy hi t
    rw [hx t, hy t, hi]
    simp only [planarPathCoefficientIntegral,hz]
    simp
    ring
  obtain ⟨τ, hτ, hm, he, hle, hQ⟩ := d.exists_local_price_difference_compensators hT μ ℱ hc
    B U (fun t o => a t (X o t)) (fun t o => a t (Y o t)) (fun t o => b t (X o t)) (fun t o => b t (Y o t))
    (fun t o => Real.exp (X o t).1) (fun t o => Real.exp (Y o t).1)
    hB hU hBc hUc hBU (ha X hXa) (ha Y hYa) (hb X hXa) (hb Y hYa) (hsa X hXa) (hsa Y hYa)
    (hsc X) (hsc Y) J₁ J₂ K₁ K₂ hJ₁ hJ₂ hK₁ hK₂ hE χ hχ hχm hχe
  refine ⟨τ, hτ, hm, he, hle, fun n => ?_⟩
  have hma (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t o => Z o t)) :=
    d.progressiveRealExtension_measurable hT.le ℱ _ (ha Z hZa)
  have hmb (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t o => Z o t)) :=
    d.progressiveRealExtension_measurable hT.le ℱ _ (hb Z hZa)
  let variance := fun (s : ℝ) (o : Ω) =>
    let t := scalarTimeClamp d.T hT.le s
    (a t (X o t) - a t (Y o t))^2 + (b t (X o t) - b t (Y o t))^2
  have hmvar : Measurable (fun w : ℝ × Ω => variance w.1 w.2) :=
    (((hma X hXa).sub (hma Y hYa)).pow_const 2).add
    (((hmb X hXa).sub (hmb Y hYa)).pow_const 2)
  refine ⟨(d.stoppedBracketDensity_measurable variance hmvar (τ n)
    (d.finite_stoppingTime_measurable ℱ (τ n) (hτ n))).comp measurable_swap, ?_⟩
  have hcoeff : (fun s o => ((d.progressiveRealExtension hT.le (fun t o => a t (X o t)) s o -
      d.progressiveRealExtension hT.le (fun t o => a t (Y o t)) s o)^2 +
      (d.progressiveRealExtension hT.le (fun t o => b t (X o t)) s o -
      d.progressiveRealExtension hT.le (fun t o => b t (Y o t)) s o)^2) *
      d.stoppedBracketDensity (fun _ _ => 1) (τ n) s o) = d.stoppedBracketDensity (fun s o =>
        let t := scalarTimeClamp d.T hT.le s
        (a t (X o t) - a t (Y o t))^2 + (b t (X o t) - b t (Y o t))^2) (τ n) := by
    classical
    funext s o
    by_cases h : s ∈ Iic (τ n o).val <;> simp [stoppedBracketDensity, progressiveRealExtension, h]
  have hcoeff' := congrArg (fun (f : ℝ → Ω → ℝ) (w : Ω × ℝ) => f w.2 w.1) hcoeff
  dsimp only at hcoeff'
  simpa only [hcoeff, hcoeff'] using hQ n


end
end LSV.Calibration.CIR
