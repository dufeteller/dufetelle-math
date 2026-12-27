/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedGraphLimit
import DufetelleMath.MathematicalFinance.CIRPhysicalOrbitLimit
import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem

/-! Transfer a common graph estimate to a family of limiting equations. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

/-- Applying the common estimate over the approximation index and all physical
indices at once keeps the constant independent of the duration and price center. -/
theorem cirPhysicalJetEstimates_of_limit (n : ℕ)
    (A : ℕ → ∀ i, CIRPhysicalJetEquation ν rate (j i) (T i))
    (P : ∀ i, CIRPhysicalJetEquation ν rate (j i) (T i))
    (h : ∀ i, PairedGraphLimit (fun m => A m i) (P i))
    {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (R : ∀ m i, CIRPhysicalJetResolution hν hr (A m i) B₀ B₁)
    (he : CIRPhysicalJetEstimates hν hr (fun p : ℕ × ι => j p.2)
      (fun p => T p.2) n (fun p => A p.1 p.2)) :
    CIRPhysicalJetEstimates hν hr j T n P := by
  intro _ _ _ _ S X data f₀ f₁ hd hf hf₀ hf₁
  have H := @he B₀ B₁ h₀ h₁ (fun p => R p.1 p.2) (fun p => X p.2)
    (fun p => data p.2) (fun p => f₀ p.2) (fun p => f₁ p.2)
    (fun p => hd p.2) (fun p => hf p.2) (fun p => hf₀ p.2) (fun p => hf₁ p.2)
  refine H.elim fun B hB => ⟨B,hB.1,?_⟩
  intro i x
  have l := (h i).tendsto_solve (fun m => R m i) (S i) (f₁ i x)
  have l₀ := (continuous_fst.tendsto ((S i).solve (f₁ i x))).comp l
  have l₁ := (continuous_snd.tendsto ((S i).solve (f₁ i x))).comp l
  exact ⟨hasPhysicalOrbitBound_of_tendsto hν hr (j i) false l₀ (fun m => (hB.2 (m,i) x).1),
    hasPhysicalOrbitBound_of_tendsto hν hr (j i) true l₁ (fun m => (hB.2 (m,i) x).2)⟩

end DufetelleMath.MathematicalFinance
