/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaMomentCutoff
import DufetelleMath.MathematicalFinance.CIRCompactMomentSpatialTests
import DufetelleMath.MathematicalFinance.CIRBochnerMomentProfileLimit
import Foundations.Analysis.WeightedPriceTestDifference
import Foundations.Analysis.BochnerOperatorComposition

/-! Project compact physical distributional tests to the original-gamma moment at every price test. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirBochnerMomentWeakGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerMomentWeakSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)

/-- Weak horizontal derivatives in the physical Bochner graph project to weak derivatives of
all smooth original-gamma moments, after removal of the compact factor cutoff in L². -/
theorem cirBochnerFactorMoment_weakTest {ψ : ℝ → ℝ} (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ)
    (u v : Lp V 2 τ)
    (hWeak : ∀ test : cirInteriorTests,
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ v =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ u)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (L D : H →L[ℝ] ℝ) (hL : ∀ z, L z = ∫ x, z x*φ x)
    (hD : ∀ z, D z = -(∫ x, z x*deriv φ x)) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
    L.compLpL 2 τ (M.compLpL 2 τ v) = D.compLpL 2 τ (M.compLpL 2 τ u) := by
  intro M
  let ψε (ε : ℝ) (y : ℝ) := ψ y*cirCompactCutoff ε y
  have hLp (ε : ℝ) : MemLp (ψε ε) 2 γ := memLp_cirGammaMomentCutoff hψ ε
  let A (ε : ℝ) := cirClosedEnergyFactorMoment hν hr j heavy (hLp ε) 0
  let F (ε : ℝ) := L.compLpL 2 τ ((A ε).compLpL 2 τ v)
  let G (ε : ℝ) := D.compLpL 2 τ ((A ε).compLpL 2 τ u)
  have he (ε : ℝ) (hε : 0 < ε) : F ε = G ε := by
    have hc := cirCompactCutoff_smooth_support hε
    have hS : ContDiff ℝ ∞ (ψε ε) := hψS.mul hc.1
    have hC : HasCompactSupport (ψε ε) := hc.2.1.mul_left
    have hI : tsupport (ψε ε) ⊆ Ioi 0 := tsupport_mul_subset_right.trans hc.2.2
    have hg := cirGamma_compactProfile_smooth ν rate (ψε ε) hS hC hI
    let test := cirInteriorTensorTest φ (fun y => ψε ε y*gammaPDFReal ν rate y) hφ hφC hg.1 hg.2.1 hg.2.2
    have hVal : L.comp (A ε) = cirPriceValueTest ν₀ hr j heavy test := by
      apply ContinuousLinearMap.ext
      intro z
      have hz := cirPriceValueTest_gammaMoment hν hr j heavy (hLp ε) z φ hφ hφC hS hC hI
      exact (hL (A ε z)).trans hz.symm
    have hDer : D.comp (A ε) = cirPriceWeakDerivativeTest ν₀ hr j heavy test := by
      apply ContinuousLinearMap.ext
      intro z
      have hz := cirPriceWeakDerivativeTest_gammaMoment hν hr j heavy (hLp ε) z φ hφ hφC hS hC hI
      exact (hD (A ε z)).trans hz.symm
    have hV : (L.comp (A ε)).compLpL 2 τ v = F ε :=
      congrArg (fun P : Lp V 2 τ →L[ℝ] Lp ℝ 2 τ => P v) (compLpL_comp τ 2 L (A ε))
    have hU : (D.comp (A ε)).compLpL 2 τ u = G ε :=
      congrArg (fun P : Lp V 2 τ →L[ℝ] Lp ℝ 2 τ => P u) (compLpL_comp τ 2 D (A ε))
    rw [hVal] at hV
    rw [hDer] at hU
    exact hV.symm.trans ((hWeak test).trans hU)
  have hCut : Tendsto (fun ε : ℝ => (hLp ε).toLp (ψε ε)) (𝓝[>] 0) (𝓝 (hψ.toLp ψ)) :=
    tendsto_cirGammaMomentCutoff hψ
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (L.compLpL 2 τ (M.compLpL 2 τ v))) :=
    ((L.compLpL 2 τ).continuous.tendsto _).comp
      (tendsto_cirBochnerFactorMoment_of_profile hν hr j heavy hLp hψ hCut 0 v)
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (D.compLpL 2 τ (M.compLpL 2 τ u))) :=
    ((D.compLpL 2 τ).continuous.tendsto _).comp
      (tendsto_cirBochnerFactorMoment_of_profile hν hr j heavy hLp hψ hCut 0 u)
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  have hEq : F =ᶠ[𝓝[>] 0] G := hPos.mono he
  exact tendsto_nhds_unique_of_eventuallyEq hF hG hEq

end DufetelleMath.MathematicalFinance
