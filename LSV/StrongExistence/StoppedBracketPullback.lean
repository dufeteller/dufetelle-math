/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.BracketEnergyPullback
import LSV.LocalizedBracketPieceGluing

/-! Adapted pullback transports genuine stopped integrals on one exhausting sequence. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- The actual stopped integral certificates pull back on the same sequence of
stops. The target driver identity holds simultaneously in time. -/
theorem LocalBracketIntegralOnStops.pullback_integral_properties
    {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F θ : ℝ → Ω → ℝ}
    {σ : ℕ → Ω → Icc (0 : ℝ) d.T} {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (hJ : d.LocalBracketIntegralOnStops hT μ ℱ W F θ σ J)
    (hθ : Measurable (fun w : ℝ × Ω => θ w.1 w.2))
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous (W · ω))
    (hσ : ∀ n, IsStoppingTime ℱ (fun ω => (σ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hmono : ∀ᵐ ω ∂μ, Monotone (σ · ω))
    (hend : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n ω).val = d.T)
    (X : Ω' → Ω) (hX : Measurable X) (hLaw : HasLaw X μ ν)
    (hpast : ∀ t, Measurable[𝒢 t, ℱ t] X) (V : Icc (0 : ℝ) d.T → Ω' → ℝ)
    (hnoise : ∀ᵐ ω ∂ν, ∀ t, W t (X ω) = V t ω) :
    let σ' := fun n ω => σ n (X ω)
    (∀ n, IsStoppingTime 𝒢 (fun ω => (σ' n ω : WithTop (Icc (0 : ℝ) d.T)))) ∧
    (∀ᵐ ω ∂ν, Monotone (σ' · ω)) ∧
    (∀ᵐ ω ∂ν, ∃ N : ℕ, ∀ n ≥ N, (σ' n ω).val = d.T) ∧
    StronglyAdapted 𝒢 (fun t ω => J (X ω) t) ∧
    ∀ n, d.IsFiniteBracketEnergyItoIntegral hT ν 𝒢
      (fun t ω => V (min t (σ' n ω)) ω)
      (d.stoppedBracketDensity (fun s ω => θ s (X ω)) (σ' n))
      (fun s ω => F s (X ω)) (fun t ω => J (X ω) (min t (σ' n ω))) := by
  have hae {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : ∀ᵐ ω ∂ν, p (X ω) := by
    rw [← hLaw.map_eq] at hp
    exact ae_of_ae_map hX.aemeasurable hp
  refine ⟨fun n t => (hpast t) (hσ n t), hae hmono, hae hend,
    fun t => (hJ.integral_adapted t).comp_measurable (hpast t), ?_⟩
  intro n
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0, le_rfl, hT⟩⟩
  have hs := hW.stoppedProcess hWc (hσ n)
  have hσm := d.finite_stoppingTime_measurable ℱ (σ n) (hσ n)
  have hWm (t) : Measurable (fun ω => W (min t (σ n ω)) ω) := by
    convert ((hs t).mono (ℱ.le _)).measurable using 1
    funext ω
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact (hJ.integral_property n).pullback
    (d.stoppedBracketDensity_measurable θ hθ (σ n) hσm)
    hWm
    X hX hLaw hpast _ (hnoise.mono (fun ω hw t => hw (min t (σ n (X ω)))))

end LSV.OriginalLSVCoefficientValues
