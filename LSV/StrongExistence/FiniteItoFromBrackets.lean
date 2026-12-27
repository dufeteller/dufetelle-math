/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedFiniteCrossCompensator
import LSV.LocalizedIntegralUnitField
import LSV.LocalizedVariableBracketFiniteCompensator

/-! Identification of a genuine stochastic integral from a martingale and
its exact square and mixed brackets. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option maxHeartbeats 4200000 in
/-- The compensators of a candidate and its driver characterize the actual
finite-energy Itô integral. This permits time restrictions without requiring
a shifted grid to coincide with the original grid. -/
theorem finiteBracketEnergy_integral_of_actual_brackets
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W Y U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hY : Martingale Y ℱ μ)
    (hWc : ∀ w, Continuous (W · w)) (hYc : ∀ w, Continuous (Y · w))
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hY₂ : ∀ t, MemLp (Y t) 2 μ)
    (hY₀ : Y ⟨0,le_rfl,hT.le⟩ =ᵐ[μ] 0)
    (hU : IsStronglyProgressive ℱ U)
    (θ : ℝ → Ω → ℝ) (hθm : Measurable (fun z : ℝ × Ω => θ z.1 z.2))
    (hθi : Integrable (fun z : Ω × ℝ => θ z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθ₀ : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ z.2 z.1) :
    let F := d.progressiveRealExtension hT.le U
    let q := fun s w => (F s w)^2 * θ s w
    let c := fun s w => F s w * θ s w
    Integrable (fun z : Ω × ℝ => q z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))) →
    Martingale (fun t w => (W t w)^2 - d.bracketDensityPrimitive θ t w) ℱ μ →
    Martingale (fun t w => (Y t w)^2 - d.bracketDensityPrimitive q t w) ℱ μ →
    Martingale (fun t w => W t w * Y t w - d.bracketDensityPrimitive c t w) ℱ μ →
    d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ F Y := by
  intro F q c hqi hWQ hYQ hXY
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let V := fun (_ : Icc (0 : ℝ) d.T) (_ : Ω) => (1 : ℝ)
  let A := d.bracketDensityPrimitive q
  have hFm := d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hqm : Measurable (fun z : ℝ × Ω => q z.1 z.2) := (hFm.pow_const 2).mul hθm
  have hcm : Measurable (fun z : ℝ × Ω => c z.1 z.2) := hFm.mul hθm
  have hpos : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0 ≤ θ z.2 z.1 ∧ 0 ≤ q z.2 z.1 ∧ (c z.2 z.1)^2 ≤ θ z.2 z.1 * q z.2 z.1 := by
    filter_upwards [hθ₀] with z hz
    refine ⟨hz,mul_nonneg (sq_nonneg _) hz,le_of_eq ?_⟩
    dsimp [c,q]
    ring
  have hE := d.bracketEnergy_memLp_of_integrable_square μ θ F hθm hFm hθ₀ hqi
  obtain ⟨J,_,hJM,hJ,hJQ,_⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ W hW θ hθm hθi hθ₀ hWQ hW₂ (ae_of_all _ hWc) U hU hE
  rw [hc] at hJM hJ hJQ
  have hYI : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ Y q (d.progressiveRealExtension hT.le V) Y :=
    d.unitField_isFiniteBracketEnergyIntegral hT μ ℱ Y q hY.stronglyAdapted hY₂ hY₀ hqi
  obtain ⟨_,hJY⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ W Y θ q c
    hW hY hθm hqm hcm hθi hqi hpos hWQ hYQ hXY hW₂ hY₂ hWc hYc
    U V (fun t w => J w t) Y hU (fun _ => stronglyMeasurable_const) hJ hYI hJM hY
  rw [hc] at hJY
  have hJY' : Martingale (fun t w => J w t*Y t w-A t w) ℱ μ := by
    convert hJY using 1
    funext t w
    congr 1
    apply integral_congr_ae (ae_of_all _ (fun s => ?_))
    change (F s w)^2*θ s w = F s w*1*(F s w*θ s w)
    ring
  have hJ₀ : (fun w => J w ⊥) =ᵐ[μ] Y ⊥ := hJ.initial_zero.trans hY₀.symm
  have hSame := martingales_eq_of_common_compensator μ ℱ (fun t w => J w t) Y A
    hJQ hYQ hJY' hJ₀ (ae_of_all _ (fun w => (J w).continuous)) (ae_of_all _ hYc)
  exact hJ.congr_integral (fun t => hSame.mono fun _ h => h t)

end LSV.OriginalLSVCoefficientValues
