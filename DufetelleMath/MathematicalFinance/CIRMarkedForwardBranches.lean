/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardMarkedBranch
import DufetelleMath.MathematicalFinance.CIRForwardIncrementFamilies
import DufetelleMath.MathematicalFinance.CIRFrozenReferenceBands

/-! Variational marked adjoints on both physical forward branches. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

local notation "j₀" => ((0 : ℤ) : ℝ)

/-- The moving Gaussian reference admits signed marked variational
adjoints on every positive initial interval of the given horizon. -/
theorem cirCompensatedGaussian_markedForwardBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, 0 < δ ∧ HasCIRInitialMarkedBranches hν hr n a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (Nat.le_succ_of_le hn) (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirIncrementJetTolerance δ)
      (cirGaussianCompensatedPriceDensityAt a b) ξ
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  obtain ⟨Q,C,k,β,hk,hβ,hf⟩ := cirCompensatedGaussian_frozenBands ha hb hν hr hξ hT₀.le ha₀
  obtain ⟨η,hη,hs⟩ := exists_cirLightTolerance hν hr ξ j₀ a Q C hk
  obtain ⟨δ,hd,hle,hi⟩ := cirCompensatedGaussian_forwardIncrements ha hb hν hr hξ ha₀ hT₀ n hn hη
  exact ⟨δ,hd,HasCIRInitialIncrements.marked hν hr n a _ _ _ _ false T₀
    (cirGaussianCompensatedPriceDensityAt a b) ξ _ hk hβ (hf j₀)
    (IsCIRLightTolerance.mono hν hr ξ j₀ hs hle) hi⟩

/-- The stationary market keeps the same variance threshold for every
finite price order, with a common short duration for the marked adjoints. -/
theorem cirPointwiseStationary_markedForwardBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ 0 < δ ∧ HasCIRInitialMarkedBranches hν hr (s-1) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (by omega) (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (cirIncrementJetTolerance δ)
      (fun _ => cirStationaryPriceDensity b) ξ (fun _ _ => 0) := by
  intro inst₀ inst₁
  obtain ⟨Q,C,k,β,hk,hβ,hf⟩ := cirPointwiseStationary_frozenBands ha hb hν hr hξ hr₀ hr₁
    hT₀.le ρ hρb ht ha₀ s hM hρ hρB
  obtain ⟨η,hη,hsmall⟩ := exists_cirLightTolerance hν hr ξ j₀ a Q C hk
  obtain ⟨τ,δ,hτ,hτ₀,hd,hle,hi⟩ := cirPointwiseStationary_forwardIncrements ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB hη
  exact ⟨τ,δ,hτ,hτ₀,hd,HasCIRInitialIncrements.marked hν hr (s-1) a _ _ _ _ true τ
    (fun _ => cirStationaryPriceDensity b) ξ _ hk hβ (hf j₀)
    (IsCIRLightTolerance.mono hν hr ξ j₀ hsmall hle) hi⟩

end DufetelleMath.MathematicalFinance
