/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCovarianceSource
import DufetelleMath.MathematicalFinance.CIRStationaryPriceScoreJet
import DufetelleMath.MathematicalFinance.CIRPointwiseCovarianceJet
import DufetelleMath.MathematicalFinance.CIRGaussianPriceJets

/-! Physical product sources for the stationary and compensated Gaussian references. -/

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
local notation "U[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

/-- The uniform estimate for two arbitrary scalar multipliers and a paired state
at one reference, with coefficient budgets fixed before the choice of the data. -/
def HasCIRReferenceProductSources (n : ℕ) (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (Q C : ℝ) : Prop :=
  ∀ (z p : cirScalarBochnerJetDomain hT (n+1)) (u : U[n]),
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRPairedPhysicalSource hν hr n (cirScalarBochnerJet hT (n+1) z) (cirScalarBochnerJet hT (n+1) p)
      J[false,n+1,u.val.1] J[true,n,u.val.2] (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q)
      (cirPairedPhysicalSourceBound ν rate n a Q C (cirScalarTimeJetNorm (s := n+1) hT z)
        (cirScalarTimeJetNorm (s := n+1) hT p) N[n,u])

variable {T₀ b a₀ ξ : ℝ}

/-- The stationary case only uses pointwise continuity of the correlation in
time. The same coefficient constants work on all initial intervals. -/
theorem cirPointwiseStationary_productSources (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀)
    (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x))
    (n : ℕ) (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < n+1+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ n+1+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRReferenceProductSources hν hr hT n a₀ (cirStationaryPriceScoreJet b)
      (cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ) (cirStationaryPriceScoreJetBound b (n+1))
      (|ξ * Real.sqrt (a₀ * rate / ν)| * M) :=
  fun z p u => cirPairedEnergyJet_priceCovarianceSource hν hr hT n hn a₀ z p u
    (isCIRBoundedPriceJet_stationaryScore hb (n+1) τ)
    (isCIRBoundedPriceJet_pointwiseCovariance τ ν rate a₀ ξ hT₀ ρ ht (n+1) hM hρ hρB)

/-- The compensated heat reference has a single pair of coefficient bounds
valid for every reference horizon and every initial interval. -/
theorem cirCompensatedGaussian_productSources (ha : 0 ≤ a₀) (hb : 1 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ ∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {T : ℝ} (hT : 0 ≤ T),
      HasCIRReferenceProductSources hν hr hT n a₀ (cirGaussianLogScoreJet ha hb hT₀)
        (cirGaussianCovarianceJet ha hb hT₀ ν) Q C := by
  obtain ⟨Q,C,hQ,hC,h⟩ := exists_cirGaussianPriceJets ha hb ν (n+1)
  refine ⟨Q,C,hQ,hC,?_⟩
  intro T₀ hT₀ T hT
  have hh := h hT₀ (volume.restrict (Ioc 0 T))
  exact fun z p u => cirPairedEnergyJet_priceCovarianceSource hν hr hT n hn a₀ z p u hh.1 hh.2

end DufetelleMath.MathematicalFinance
