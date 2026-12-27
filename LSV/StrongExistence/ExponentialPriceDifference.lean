/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalExponentialFactorFirstCoupling
import LSV.StrongExistence.LocalPriceDifference
import LSV.PlanarCompactTestLocalization

/-! The exact stopped bracket of the price difference for two factor-first
solutions of a common calibrated equation. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- Below both exit times, the difference of the exponentiated paths is
bounded even if their common initial state has no integrable price. -/
theorem stopped_exponential_difference_bounded {T : ℝ} (hT : 0 ≤ T) (R : ℝ)
    (X Y : VectorPath T) (h0 : X ⟨0, le_rfl, hT⟩ = Y ⟨0, le_rfl, hT⟩)
    (τ : Icc (0 : ℝ) T) (hX : τ ≤ planarPathExit T hT R X) (hY : τ ≤ planarPathExit T hT R Y)
    (t : Icc (0 : ℝ) T) :
    |Real.exp (X (min t τ)).1 - Real.exp (Y (min t τ)).1| ≤ 2 * Real.exp R := by
  by_cases hx : ‖X ⟨0, le_rfl, hT⟩‖ < R
  · have hy : ‖Y ⟨0, le_rfl, hT⟩‖ < R := h0 ▸ hx
    have hbound (Z : VectorPath T) (hZ₀ : ‖Z ⟨0, le_rfl, hT⟩‖ < R)
        (hZ : τ ≤ planarPathExit T hT R Z) : Real.exp (Z (min t τ)).1 ≤ Real.exp R := by
      have h := planarPathExit_stopped_norm_le T hT R Z hZ₀ (min t τ)
      rw [min_eq_left ((min_le_right _ _).trans hZ)] at h
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans ((norm_fst_le _).trans h)
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      linarith only [hbound X hx hX, hbound Y hy hY])
  · have hzero := planarPathExit_zero_of_initial_ge T hT R X (le_of_not_gt hx)
    rw [hzero] at hX
    have hτ : τ = (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T) := le_antisymm hX τ.property.1
    have ht₀ : (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T) ≤ t := t.property.1
    rw [hτ, min_eq_right ht₀, h0, sub_self, abs_zero]
    positivity

/-- On an exhausting sequence subordinate to any prescribed exhausting
localization, the difference of the two exponential prices is a martingale
with its exact common-driver bracket density. -/
theorem HasExponentialFactorFirstEquations.exists_stopped_price_difference
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (H : WholeSpaceGeneratorFluxes C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : C.HasExponentialFactorFirstEquations μ ℱ X B U)
    (hY : C.HasExponentialFactorFirstEquations μ ℱ Y B U)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω))
    (hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T) :
    let κ := fun (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) =>
      Real.exp z.1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, z))
    let a := fun (t : Icc (0 : ℝ) d.T) z => κ t z * d.rho (t.val, z)
    let b := fun (t : Icc (0 : ℝ) d.T) z => κ t z * Real.sqrt (1 - (d.rho (t.val, z))^2)
    ∃ τ : ℕ → Ω → Icc (0 : ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0 : ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (τ · ω)) ∧ (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n ω).val = d.T) ∧
      (∀ n ω, τ n ω ≤ χ n ω) ∧ ∀ n,
        let q := d.stoppedBracketDensity (fun s ω =>
          let t := scalarTimeClamp d.T hT.le s
          (a t (X ω t) - a t (Y ω t))^2 + (b t (X ω t) - b t (Y ω t))^2) (τ n)
        let D := fun t ω => Real.exp (X ω (min t (τ n ω))).1 - Real.exp (Y ω (min t (τ n ω))).1
        Measurable (fun w : Ω × ℝ => q w.2 w.1) ∧
          Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
          Martingale D ℱ μ ∧
          Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ := by
  intro κ a b
  obtain ⟨J₁, K₁, L₁, hJ₁, hK₁, -, hE₁⟩ := hX
  obtain ⟨J₂, K₂, L₂, hJ₂, hK₂, -, hE₂⟩ := hY
  have hprog (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
      (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      IsStronglyProgressive ℱ (fun t ω => f (t.val, Z ω t)) := by
    have hZ := hZa.isStronglyProgressive_of_continuous (fun ω => (Z ω).continuous)
    intro t
    have he : @Measurable (Iic t × Ω) (ℝ × ℝ)
      (Subtype.instMeasurableSpace.prod (ℱ t)) inferInstance (fun w => Z w.2 w.1.1) := (hZ t).measurable
    have ht : @Measurable (Iic t × Ω) ℝ
      (Subtype.instMeasurableSpace.prod (ℱ t)) inferInstance (fun w => w.1.1.val) :=
      measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
    exact (hf.comp (ht.prodMk he)).stronglyMeasurable
  have hκ : Measurable (fun w : ℝ × (ℝ × ℝ) =>
      Real.exp w.2.1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density w)) :=
    measurable_snd.fst.exp.mul (C.effectiveVariance_measurable H).sqrt
  have ha (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      IsStronglyProgressive ℱ (fun t ω => a t (Z ω t)) :=
    hprog _ (hκ.mul d.rho_measurable) Z hZa
  have hb (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      IsStronglyProgressive ℱ (fun t ω => b t (Z ω t)) :=
    hprog _ (hκ.mul ((measurable_const.sub (d.rho_measurable.pow_const 2)).sqrt)) Z hZa
  have hsa (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      StronglyAdapted ℱ (fun t ω => Real.exp (Z ω t).1) :=
    fun t => (Real.continuous_exp.comp continuous_fst).comp_stronglyMeasurable (hZa t)
  have hsc (Z : Ω → VectorPath d.T) (ω : Ω) : Continuous (fun t => Real.exp (Z ω t).1) :=
    (Real.continuous_exp.comp continuous_fst).comp (Z ω).continuous
  have hE : ∀ᵐ ω ∂μ, ∀ t, Real.exp (X ω t).1 - Real.exp (Y ω t).1 =
      (J₁ ω t - J₂ ω t) + (K₁ ω t - K₂ ω t) := by
    filter_upwards [hE₁, hE₂, hinit] with ω hx hy hi t
    rw [(hx t).1, (hy t).1, hi]
    ring
  obtain ⟨τ, hτ, hm, he, hle, hQ⟩ := d.exists_local_price_difference_compensators hT μ ℱ hc
    B U (fun t ω => a t (X ω t)) (fun t ω => a t (Y ω t)) (fun t ω => b t (X ω t)) (fun t ω => b t (Y ω t))
    (fun t ω => Real.exp (X ω t).1) (fun t ω => Real.exp (Y ω t).1)
    hB hU hBc hUc hBU (ha X hXa) (ha Y hYa) (hb X hXa) (hb Y hYa) (hsa X hXa) (hsa Y hYa)
    (hsc X) (hsc Y) J₁ J₂ K₁ K₂ hJ₁ hJ₂ hK₁ hK₂ hE χ hχ hχm hχe
  refine ⟨τ, hτ, hm, he, hle, fun n => ?_⟩
  have hma (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :=
    d.progressiveRealExtension_measurable hT.le ℱ _ (ha Z hZa)
  have hmb (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :=
    d.progressiveRealExtension_measurable hT.le ℱ _ (hb Z hZa)
  let variance := fun (s : ℝ) (ω : Ω) =>
    let t := scalarTimeClamp d.T hT.le s
    (a t (X ω t) - a t (Y ω t))^2 + (b t (X ω t) - b t (Y ω t))^2
  have hmvar : Measurable (fun w : ℝ × Ω => variance w.1 w.2) :=
    (((hma X hXa).sub (hma Y hYa)).pow_const 2).add
    (((hmb X hXa).sub (hmb Y hYa)).pow_const 2)
  refine ⟨(d.stoppedBracketDensity_measurable variance hmvar (τ n)
    (d.finite_stoppingTime_measurable ℱ (τ n) (hτ n))).comp measurable_swap, ?_⟩
  have hcoeff : (fun s ω => ((d.progressiveRealExtension hT.le (fun t ω => a t (X ω t)) s ω -
      d.progressiveRealExtension hT.le (fun t ω => a t (Y ω t)) s ω)^2 +
      (d.progressiveRealExtension hT.le (fun t ω => b t (X ω t)) s ω -
      d.progressiveRealExtension hT.le (fun t ω => b t (Y ω t)) s ω)^2) *
      d.stoppedBracketDensity (fun _ _ => 1) (τ n) s ω) = d.stoppedBracketDensity (fun s ω =>
        let t := scalarTimeClamp d.T hT.le s
        (a t (X ω t) - a t (Y ω t))^2 + (b t (X ω t) - b t (Y ω t))^2) (τ n) := by
    classical
    funext s ω
    by_cases h : s ∈ Iic (τ n ω).val <;> simp [stoppedBracketDensity, progressiveRealExtension, h]
  have hcoeff' := congrArg (fun (f : ℝ → Ω → ℝ) (w : Ω × ℝ) => f w.2 w.1) hcoeff
  dsimp only at hcoeff'
  simpa only [hcoeff, hcoeff'] using hQ n

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
