/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.StoppedPriceDifference

/-! Simultaneous localization of the two prices and of their difference. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues

/-- The four local integrals can be stopped on the same exhausting sequence,
under any further prescribed exhausting localization. The actual price
difference has the resulting integrable squared coefficient as its bracket. -/
theorem exists_local_price_difference_compensators
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (B U a b c e S₁ S₂ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (ha : IsStronglyProgressive ℱ a) (hb : IsStronglyProgressive ℱ b)
    (he : IsStronglyProgressive ℱ c) (hf : IsStronglyProgressive ℱ e)
    (hS₁a : StronglyAdapted ℱ S₁) (hS₂a : StronglyAdapted ℱ S₂)
    (hS₁c : ∀ ω, Continuous (S₁ · ω)) (hS₂c : ∀ ω, Continuous (S₂ · ω))
    (J₁ J₂ K₁ K₂ : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJ₁ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B (d.progressiveRealExtension hT.le a) J₁)
    (hJ₂ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B (d.progressiveRealExtension hT.le b) J₂)
    (hK₁ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U (d.progressiveRealExtension hT.le c) K₁)
    (hK₂ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U (d.progressiveRealExtension hT.le e) K₂)
    (hE : ∀ᵐ ω ∂μ, ∀ t, S₁ t ω - S₂ t ω = (J₁ ω t - J₂ ω t) + (K₁ ω t - K₂ ω t))
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω))
    (hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T) :
    ∃ τ : ℕ → Ω → Icc (0 : ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0 : ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (τ · ω)) ∧ (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n ω).val = d.T) ∧
      (∀ n ω, τ n ω ≤ χ n ω) ∧ ∀ n,
        let θ := d.stoppedBracketDensity (fun _ _ => 1) (τ n)
        let q := fun s ω => ((d.progressiveRealExtension hT.le a s ω -
          d.progressiveRealExtension hT.le b s ω)^2 + (d.progressiveRealExtension hT.le c s ω -
          d.progressiveRealExtension hT.le e s ω)^2) * θ s ω
        let D := fun t ω => S₁ (min t (τ n ω)) ω - S₂ (min t (τ n ω)) ω
        Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
          Martingale D ℱ μ ∧
          Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ := by
  obtain ⟨σ₁, hs₁, hm₁, he₁, hIs₁⟩ := (show _ from hJ₁)
  obtain ⟨σ₂, hs₂, hm₂, he₂, hIs₂⟩ := (show _ from hJ₂)
  obtain ⟨σ₃, hs₃, hm₃, he₃, hIs₃⟩ := (show _ from hK₁)
  obtain ⟨σ₄, hs₄, hm₄, he₄, hIs₄⟩ := (show _ from hK₂)
  let τ := fun n ω => min (min (σ₁ n ω) (σ₂ n ω)) (min (min (σ₃ n ω) (σ₄ n ω)) (χ n ω))
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [τ, WithTop.coe_min] using ((hs₁ n).min (hs₂ n)).min (((hs₃ n).min (hs₄ n)).min (hχ n))
  have hτm : ∀ᵐ ω ∂μ, Monotone (τ · ω) := by
    filter_upwards [hm₁, hm₂, hm₃, hm₄, hχm] with ω h₁ h₂ h₃ h₄ h₅
    intro m n hmn
    exact min_le_min (min_le_min (h₁ hmn) (h₂ hmn)) (min_le_min (min_le_min (h₃ hmn) (h₄ hmn)) (h₅ hmn))
  have hτe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n ω).val = d.T := by
    filter_upwards [he₁, he₂, he₃, he₄, hχe] with ω h₁ h₂ h₃ h₄ h₅
    have H := (((eventually_atTop.2 h₁).and (eventually_atTop.2 h₂)).and
      (((eventually_atTop.2 h₃).and (eventually_atTop.2 h₄)).and (eventually_atTop.2 h₅)))
    apply eventually_atTop.1
    filter_upwards [H] with n ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
    change min (min (σ₁ n ω).val (σ₂ n ω).val) (min (min (σ₃ n ω).val (σ₄ n ω).val) (χ n ω).val) = d.T
    simp only [h₁, h₂, h₃, h₄, h₅, min_self]
  refine ⟨τ, hτ, hτm, hτe, fun n ω => (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro n θ q D
  have hl₁ (ω : Ω) : τ n ω ≤ σ₁ n ω := (min_le_left _ _).trans (min_le_left _ _)
  have hl₂ (ω : Ω) : τ n ω ≤ σ₂ n ω := (min_le_left _ _).trans (min_le_right _ _)
  have hl₃ (ω : Ω) : τ n ω ≤ σ₃ n ω := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hl₄ (ω : Ω) : τ n ω ≤ σ₄ n ω := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  let Js := fun (J : Ω → C(Icc (0 : ℝ) d.T, ℝ)) t ω => J ω (min t (τ n ω))
  have hI₁ := hJ₁.finite_at_smaller_stop (hT := hT) hc hB hBc ha hIs₁ n (hs₁ n) (hτ n) hl₁
  have hI₂ := hJ₂.finite_at_smaller_stop (hT := hT) hc hB hBc hb hIs₂ n (hs₂ n) (hτ n) hl₂
  have hI₃ := hK₁.finite_at_smaller_stop (hT := hT) hc hU hUc he hIs₃ n (hs₃ n) (hτ n) hl₃
  have hI₄ := hK₂.finite_at_smaller_stop (hT := hT) hc hU hUc hf hIs₄ n (hs₄ n) (hτ n) hl₄
  obtain ⟨hqi, hM, hQ⟩ := d.stopped_price_integrals_difference_compensator hT μ ℱ hc B U a b c e
    (Js J₁) (Js J₂) (Js K₁) (Js K₂) hB hU hBc hUc hBU (τ n) (hτ n) ha hb he hf
    (hIs₁.martingale_at_smaller_stop (hT := hT) n (hτ n) hl₁)
    (hIs₂.martingale_at_smaller_stop (hT := hT) n (hτ n) hl₂)
    (hIs₃.martingale_at_smaller_stop (hT := hT) n (hτ n) hl₃)
    (hIs₄.martingale_at_smaller_stop (hT := hT) n (hτ n) hl₄) hI₁ hI₂ hI₃ hI₄
  let I := fun t ω => (Js J₁ t ω - Js J₂ t ω) + (Js K₁ t ω - Js K₂ t ω)
  have hDa : StronglyAdapted ℱ D := by
    let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0, le_rfl, hT.le⟩⟩
    have h := (hS₁a.sub hS₂a).stoppedProcess (fun ω => (hS₁c ω).sub (hS₂c ω)) (hτ n)
    convert h using 1
    funext t ω
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rfl
  have hDE (t : Icc (0 : ℝ) d.T) : I t =ᵐ[μ] D t := hE.mono (fun ω h => (h (min t (τ n ω))).symm)
  refine ⟨hqi, hM.congr hDa hDE, ?_⟩
  have hAa : StronglyAdapted ℱ (fun t ω => d.bracketDensityPrimitive q t ω) := by
    intro t
    have h := ((hM.stronglyAdapted t).pow 2).sub (hQ.stronglyAdapted t)
    convert h using 1
    funext ω
    dsimp only [Pi.sub_apply, Pi.pow_apply, I]
    ring
  apply hQ.congr (fun t => ((hDa t).pow 2).sub (hAa t))
  intro t
  filter_upwards [hDE t] with ω hω
  change (I t ω)^2 - d.bracketDensityPrimitive q t ω = (D t ω)^2 - d.bracketDensityPrimitive q t ω
  rw [hω]

end LSV.OriginalLSVCoefficientValues
