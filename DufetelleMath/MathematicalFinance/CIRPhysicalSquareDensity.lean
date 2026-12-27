/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ContinuousSquareDensity
import DufetelleMath.MathematicalFinance.CIRPhysicalProbability
import DufetelleMath.MathematicalFinance.CIRRegularReference
import DufetelleMath.MathematicalFinance.CIRLightFactorPower
import DufetelleMath.MathematicalFinance.CIRPhysicalLawKernel

/-! Narrow continuity, all polynomial factor moments and space-time control. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 (0 : ℤ) (x).val.1

variable (p : ℝ → ℝ → ℝ)

local notation "Law" => cirPhysicalStateLaw hν hr hT n p

/-- The original product reference varies in time. All physical laws
of the solution have continuous densities in one fixed light pivot. -/
theorem IsCIRNonnegativeState.squareDensity {x : X} (hx : IsCIRNonnegativeState hν hr hT n x)
    (hp : IsCIRRegularReference ν rate T p) :
    HasContinuousSquareDensity μ (Law x) := by
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr ((0 : ℤ) : ℝ) false
  let D (t : Θ) (z : ℝ × ℝ) := p t.val z.1 / cirPriceBandWeight 0 z.1
  have hd (t : Θ) : cirPriceGammaLaw ν rate (p t.val) =
      (μ).withDensity (ENNReal.ofReal ∘ D t) := by
    refine (cirLightEnergyMeasure_withDensity_price hν hr ((0 : ℤ) : ℝ)
      (p t.val) (hp.1 t).1).trans (withDensity_congr_ae ?_)
    exact ae_of_all _ fun z => by simp only [Function.comp_apply,D,Int.cast_zero]
  have he : Law x = fun t : Θ => ((μ).withDensity (ENNReal.ofReal ∘ D t)).withDensity
      (fun z => ENNReal.ofReal (1 + L[x].val.1 t z)) :=
    funext fun t => congrArg (fun m : Measure (ℝ × ℝ) =>
      m.withDensity (fun z => ENNReal.ofReal (1 + L[x].val.1 t z))) (hd t)
  rw [he]
  obtain ⟨B,hB,hb⟩ := hp.2.2.2
  exact hasContinuousSquareDensity_of_relative D (fun t => (hp.2.1 t).comp continuous_fst)
    (fun z => hp.2.2.1 z.1) hB (fun t z => hb t z.1)
    (fun t z => div_nonneg ((hp.1 t).2.1 z.1) (cirPriceBandWeight_pos 0 z.1).le)
    L[x].val.1 (fun t => (hx t 0).1)

end DufetelleMath.MathematicalFinance
