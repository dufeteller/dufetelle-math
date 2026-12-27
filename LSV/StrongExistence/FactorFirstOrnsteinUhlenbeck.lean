/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalExponentialFactorFirstCoupling
import LSV.StrongExistence.OrnsteinUhlenbeckFactor
import LSV.LocalizedUnitClockIntegralUniqueness

/-! Uniqueness of the actual factor coordinate in the exp–OU profile. -/

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- The factor coordinates of two exp–OU solutions driven by the same
factor Brownian motion coincide. The equality of their additive inputs
comes from uniqueness of the genuine constant-coefficient Itô integral. -/
theorem HasExponentialFactorFirstEquations.ou_factor_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X Y : Ω → VectorPath d.T) (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (hX : C.HasExponentialFactorFirstEquations μ ℱ X B U)
    (hY : C.HasExponentialFactorFirstEquations μ ℱ Y B U)
    (h₀ : ∀ᵐ ω ∂μ, (X ω ⟨0, le_rfl, hT.le⟩).2 = (Y ω ⟨0, le_rfl, hT.le⟩).2)
    (κ θ σ : ℝ) (hb : ∀ s ∈ Icc 0 d.T, ∀ y, d.b (s, y) = κ * (θ - y))
    (hη : ∀ s ∈ Icc 0 d.T, ∀ y, d.eta (s, y) = σ) :
    ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 = (Y ω t).2 := by
  obtain ⟨J₁, K₁, L, -, -, hL, hXL⟩ := hX
  obtain ⟨J₂, K₂, K, -, -, hK, hYK⟩ := hY
  have hηZ (Z : Ω → VectorPath d.T) :
      (fun (t : Icc (0 : ℝ) d.T) ω => d.eta (t.val, (Z ω t).2)) = fun _ _ => σ :=
    funext (fun t => funext (fun ω => hη t.val t.property (Z ω t).2))
  rw [hηZ X] at hL
  rw [hηZ Y] at hK
  have he := hL.unique (hT := hT) hK hB.martingale hB.square_martingale hB.memLp_two hBc
    (fun _ => stronglyMeasurable_const)
  filter_upwards [h₀, hXL, hYK, he] with ω hi hx hy hLK
  let extend := scalarTimeClamp d.T hT.le
  let N := fun s => L ω (extend s)
  let x₀ := (X ω ⟨0, le_rfl, hT.le⟩).2
  let x := fun s => (X ω (extend s)).2
  let y := fun s => (Y ω (extend s)).2
  have hxc : Continuous x := (continuous_snd.comp (X ω).continuous).comp extend.continuous
  have hyc : Continuous y := (continuous_snd.comp (Y ω).continuous).comp extend.continuous
  have hdrift (Z : VectorPath d.T) (s : ℝ) (hs : s ∈ Icc 0 d.T) :
      planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le s Z =
        ∫ r in 0..s, κ * (θ - (Z (extend r)).2) := by
    rw [intervalIntegral.integral_of_le hs.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hb r ⟨hr.1.le, hr.2.trans hs.2⟩ (Z (extend r)).2
  have hxE (s : ℝ) (hs : s ∈ Icc 0 d.T) : x s = x₀ + N s + ∫ r in 0..s, κ * (θ - x r) := by
    have he := (hx (extend s)).2
    have htime : (extend s).val = s := scalarTimeClamp_value d.T hT.le s hs
    rw [htime, hdrift (X ω) s hs] at he
    dsimp only [x, x₀, N]
    rw [he]
    ring
  have hyE (s : ℝ) (hs : s ∈ Icc 0 d.T) : y s = x₀ + N s + ∫ r in 0..s, κ * (θ - y r) := by
    have he := (hy (extend s)).2
    have htime : (extend s).val = s := scalarTimeClamp_value d.T hT.le s hs
    rw [← hi, ← hLK (extend s), htime, hdrift (Y ω) s hs] at he
    dsimp only [y, x₀, N]
    rw [he]
    ring
  have heq := ornsteinUhlenbeck_pathwise_unique κ θ x₀ d.T N x y hxc hyc hxE hyE
  intro t
  have ht : extend t.val = t := Subtype.ext (scalarTimeClamp_value d.T hT.le t.val t.property)
  simpa only [x, y, ht] using heq t.property

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
