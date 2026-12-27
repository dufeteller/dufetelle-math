/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRReferenceProductSources
import DufetelleMath.MathematicalFinance.CIRPairedPureSource

/-! Simultaneous pure and product sources at both physical references. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)

/-- The same coefficient budgets control the terms with and without a state. -/
def HasCIRReferenceSources (n : ℕ) (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (Q C : ℝ) : Prop :=
  HasCIRReferenceProductSources hν hr hT n a₀ q c Q C ∧
  ∀ (z p : cirScalarBochnerJetDomain hT (n+1)),
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRPairedPureSource hν hr hT n z p (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q)
      (cirPairedPureSourceBound hν hr n a Q C (cirScalarTimeJetNorm (s := n+1) hT z)
        (cirScalarTimeJetNorm (s := n+1) hT p))

theorem hasCIRReferenceSources_of_jets (n : ℕ) (hn : 2 ≤ n) (a₀ : ℝ)
    {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C) :
    HasCIRReferenceSources hν hr hT n a₀ q c Q C :=
  ⟨fun z p u => cirPairedEnergyJet_priceCovarianceSource hν hr hT n hn a₀ z p u hq hc,
   fun z p => cirScalar_priceCovarianceSource hν hr hT n a₀ z p hq hc⟩

variable {T₀ b a₀ ξ : ℝ}

/-- The stationary case only uses pointwise continuity of the correlation in
time. The same coefficient constants work on all initial intervals. -/
theorem cirPointwiseStationary_referenceSources (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x))
    (n : ℕ) (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < n+1+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ n+1+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRReferenceSources hν hr hT n a₀ (cirStationaryPriceScoreJet b)
      (cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ) (cirStationaryPriceScoreJetBound b (n+1))
      (|ξ * Real.sqrt (a₀ * rate / ν)| * M) :=
  hasCIRReferenceSources_of_jets hν hr hT n hn a₀
    (isCIRBoundedPriceJet_stationaryScore hb (n+1) τ)
    (isCIRBoundedPriceJet_pointwiseCovariance τ ν rate a₀ ξ hT₀ ρ ht (n+1) hM hρ hρB)

/-- The compensated heat reference has a single pair of coefficient bounds
valid for every reference horizon and every initial interval. -/
theorem cirCompensatedGaussian_referenceSources (ha : 0 ≤ a₀) (hb : 1 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ ∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {T : ℝ} (hT : 0 ≤ T),
      HasCIRReferenceSources hν hr hT n a₀ (cirGaussianLogScoreJet ha hb hT₀)
        (cirGaussianCovarianceJet ha hb hT₀ ν) Q C := by
  obtain ⟨Q,C,hQ,hC,h⟩ := exists_cirGaussianPriceJets ha hb ν (n+1)
  refine ⟨Q,C,hQ,hC,?_⟩
  intro T₀ hT₀ T hT
  have hh := h hT₀ (volume.restrict (Ioc 0 T))
  exact hasCIRReferenceSources_of_jets hν hr hT n hn a₀ hh.1 hh.2

end DufetelleMath.MathematicalFinance
