/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredProbabilityDensity
import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaNorm
import Foundations.MeasureTheory.ConditionalMomentUnitFibre

/-! The actual conditional factor moment of a centered CIR relative density. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- In a nonnegative centered relative density with a square-integrable
state, the original-gamma numerator is the conditional factor mean under
the physical law, with the denominator equal to one. -/
theorem cirCenteredRelativeDensity_condExp_factor {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (hu₂ : MemLp u 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0) :
    let γ := gammaMeasure ν rate
    let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z))
    (fun z : ℝ × ℝ => ∫ y, y*(1+u (z.1,y)) ∂γ) =ᵐ[ρ]
      ρ[Prod.snd | MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] := by
  intro γ ρ
  let p (z : ℝ × ℝ) := max (1+u z) 0
  let V : ℝ × ℝ → ℝ := Prod.snd
  let μ := Q.prod γ
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : NullSingletonClass γ := by dsimp only [γ,gammaMeasure]; infer_instance
  have hp : Measurable p := (measurable_const.add hu).max measurable_const
  have hp₀ (z : ℝ × ℝ) : 0 ≤ p z := le_max_right _ _
  have heq : p =ᵐ[μ] fun z => 1+u z := hpos.mono fun z hz => max_eq_left hz
  have hp₂ : MemLp p 2 μ := ((memLp_const (1 : ℝ)).add hu₂).ae_eq heq.symm
  have hpI : Integrable p μ := hp₂.integrable (by norm_num)
  have hγ := memLp_cirGammaFactor (lt_trans zero_lt_one hν) hr
  have hV₂ : MemLp V 2 μ := by
    change MemLp (fun z : ℝ × ℝ => z.2) 2 (Q.prod γ)
    refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr ?_
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hγ.integrable_sq
  have hVp : Integrable (fun z => V z*p z) μ := hV₂.integrable_mul hp₂
  have hγne : ∀ᵐ y ∂γ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hn
    exact lt_of_le_of_ne hy hn.symm
  have hV : ∀ᵐ z ∂μ, p z ≠ 0 → 0 < V z :=
    ((measurePreserving_snd (μ := Q) (ν := γ)).quasiMeasurePreserving.ae hγne).mono fun _ hz _ => hz
  have hρ : μ.withDensity (fun z => ENNReal.ofReal (p z)) = ρ :=
    withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)
  have hMap : ρ.map Prod.fst = Q := (cirCenteredRelativeDensity_priceMarginal
    (lt_trans zero_lt_one hν) hr Q u hu hpos hcenter).1
  have hpMap : (μ.withDensity (fun z => ENNReal.ofReal (p z))).map Prod.fst = Q := hρ.symm ▸ hMap
  have hEq := Measure.ae_ae_of_ae_prod heq
  have hden : ∀ᵐ x ∂Q, ∫ y, p (x,y) ∂γ = 1 := by
    filter_upwards [hcenter,hEq] with x hC hx
    rw [integral_congr_ae hx,integral_add (integrable_const 1) hC.1,hC.2]
    simp
  have hc := condExp_weightedProduct_of_unitFibre p V hp measurable_snd hpI hp₀ hV hVp hden hpMap
  change (fun z : ℝ × ℝ => ∫ y, y*p (z.1,y) ∂γ) =ᵐ[μ.withDensity (fun z => ENNReal.ofReal (p z))] _ at hc
  rw [hρ] at hc
  have hMP : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) ρ Q := ⟨measurable_fst,hMap⟩
  refine EventuallyEq.trans ?_ hc
  filter_upwards [hMP.quasiMeasurePreserving.ae hEq] with z hz
  exact integral_congr_ae (hz.mono fun y hy => congrArg (y*·) hy.symm)

end DufetelleMath.MathematicalFinance
