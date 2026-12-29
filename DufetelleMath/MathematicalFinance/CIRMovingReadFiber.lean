/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTraceMoment
import DufetelleMath.MathematicalFinance.CIRMovingPairedObservation

/-! The observed scalar representatives match the physical gamma moments at every time. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  (α : C(Icc (0:ℝ) T,ℝ)) {δ : ℝ} (hd : 0 < δ) (ha : ∀ t, δ ≤ α t)
local notation "γ" => gammaMeasure ν rate
local notation "Θ" => Icc (0:ℝ) T
local notation "D[" j "," t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false
  (α t) (hd.le.trans (ha t))

/-- The order-zero observation determines a physical conditional moment
for almost every price at each fixed date, under the original gamma law. -/
theorem scalarPriceRepresentative_ae_of_cirMovingRead
    (n : ℕ) (hs : 2 ≤ n+1) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (u : cirScalarBochnerJetDomain hT.le (n+1)) (x : cirPairedEnergyJet hν hr hT.le n)
    (t : Θ) (j : ℤ)
    (he : cirScalarMomentRead hT n j t 0 u =
      cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hd ha hψ) j t 0 x) :
    ∀ᵐ z : ℝ ∂volume, scalarPriceRepresentative hT.le hs u t z =
      ∫ y, ψ y * D[j,t] ((cirEnergyJetCoord hν hr hT.le false (n+1) 0 j x.val.1).val.1 t) (z,y) ∂γ := by
  have hu : scalarPriceRepresentative hT.le hs u t =ᵐ[volume] cirScalarMomentRead hT n j t 0 u :=
    scalarPriceRepresentative_ae hT.le hs u j t
  exact hu.trans ((Filter.EventuallyEq.of_eq (congrArg
    (fun p : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) => (p : ℝ → ℝ))
      he)).trans (cirMovingTraceMoment_ae hν hr j hψ (hd.le.trans (ha t))
        ((cirEnergyJetCoord hν hr hT.le false (n+1) 0 j x.val.1).val.1 t)))

end DufetelleMath.MathematicalFinance
