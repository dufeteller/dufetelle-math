/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetInverseFamily
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetLinear

/-! Assembling the causal inverse from compatible two-weight flux sources. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (T₀ : ℝ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

variable (n : ℕ) (P : ∀ t : Icc (0 : ℝ) T₀, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
  {X : Icc (0 : ℝ) T₀ → Type} [∀ t, NormedAddCommGroup (X t)] [∀ t, NormedSpace ℝ (X t)]

variable (f₀ : ∀ t : Icc (0 : ℝ) T₀, X t → cirJetFluxFamily (T := t.val) hν hr false)
  (f₁ : ∀ t : Icc (0 : ℝ) T₀, X t → cirJetFluxFamily (T := t.val) hν hr true)

/-- The selected graph resolutions yield the full bounded, causal linear inverse. -/
theorem hasCIRPhysicalJetInverse_of_system
    (hs : CIRPhysicalJetSystem hν hr T₀ n P)
    (hf : ∀ t, CIRPhysicalJetSources (X := X t) hν hr n (f₀ t) (f₁ t)) :
    HasCIRPhysicalJetInverse hν hr T₀ n P (X := X) f₀ f₁ := by
  refine hasCIRPhysicalJetInverse_of_assembly hν hr T₀ n P (X := X) f₀ f₁ hs hf ?_
  intro t ht B₀ B₁ B R hB hb
  have lin := cirJetSolved_linear hν hr (X := X t) (P := P t) R n (f₀ t) (f₁ t) (hf t)
  have hc := cirJetSolved_centered hν hr (X := X t) (P := P t) R n (f₀ t) (f₁ t) (hf t) (hs.2.1 t)
  refine exists_isCIRJetLinearSolution hν hr ht (X := X t) n (cirJetSolvedLight (X := X t) hν hr (P := P t) R (f₁ t))
    (cirJetSolvedHeavy (X := X t) hν hr (P := P t) R (f₁ t)) B ?_
  refine exists_cirTwoWeightTimeEnergyPriceSpace_linear_of_orbits hν hr ht (X := X t) n
    (cirJetSolvedLight (X := X t) hν hr (P := P t) R (f₁ t)) (cirJetSolvedHeavy (X := X t) hν hr (P := P t) R (f₁ t))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun j => cirPhysicalJet_light_le_heavy hν hr (j : ℝ)) ?_ hB ?_ ?_
  · exact fun j => (lin j).1
  · exact fun j => (lin j).2
  · exact fun j x => (hb j x).1.1
  · exact fun j x => (hb j x).2.1
  · exact fun x => (hc x).1
  · exact fun x => (hc x).2
  · exact fun x j => (R j).agree (cirJetFluxAt hν hr true (f₁ t x) j)
  · exact fun x j i => (hb j x).1.2 i.val (Nat.le_of_lt_succ i.isLt)
  · exact fun x j i => (hb j x).2.2 i.val (Nat.le_of_lt_succ i.isLt)

end DufetelleMath.MathematicalFinance
