/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardFrozenBranch
import DufetelleMath.MathematicalFinance.CIRJointBranches
import DufetelleMath.MathematicalFinance.CIRFrozenReferenceCorrelation

/-! The two calibrated branches carry the unique frozen diffusion on every initial interval. -/

open MeasureTheory Set ProbabilityTheory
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

/-- The compensating correlation is fixed before the perturbation.
The same law carries the SDE, the forward density and the signed marked prices. -/
theorem cirCompensatedGaussian_frozenBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, 0 < δ ∧ HasCIRInitialFrozenBranches hν hr n a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (Nat.le_succ_of_le hn) (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirIncrementJetTolerance δ)
      (cirGaussianCompensatedPriceDensityAt a b) ξ
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  have ha' := ha₀.trans_le (cirCompensatedGaussianFrozenCap_le hb hν hr hξ)
  have he := cirCompensatedGaussian_jointBranch ha hb hν hr hξ ha' hT₀ n hn
  refine he.elim fun δ hd => ⟨δ,hd.1,?_⟩
  exact HasCIRInitialJointBranches.frozen hν hr n a _ _ _ _ false T₀ (cirIncrementJetTolerance δ)
    (cirGaussianCompensatedPriceDensityAt a b) ξ _ ha hξ
    (fun t ht => cirCompensatedGaussian_frozenCorrelation hb hν hr hξ ha ha₀ hT₀.le ht.le t.prop.2)
    hd.2

/-- Under the prescribed pointwise continuous correlation, on an order-dependent
positive duration, the calibrated path law is a weak solution with unique law
for its fixed coefficients. The variance threshold is independent of the order. -/
theorem cirPointwiseStationary_frozenBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ 0 < δ ∧ HasCIRInitialFrozenBranches hν hr (s-1) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (by omega) (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (cirIncrementJetTolerance δ)
      (fun _ => cirStationaryPriceDensity b) ξ (fun _ _ => 0) := by
  intro inst₀ inst₁
  have he := cirPointwiseStationary_jointBranch ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  refine he.elim fun τ hτ => hτ.elim fun δ hd => ⟨τ,δ,hd.1,hd.2.1,hd.2.2.1,?_⟩
  exact HasCIRInitialJointBranches.frozen hν hr (s-1) a _ _ _ _ true τ (cirIncrementJetTolerance δ)
    (fun _ => cirStationaryPriceDensity b) ξ _ ha hξ
    (fun t ht' => cirPointwiseStationary_frozenCorrelation ν rate a ξ hT₀.le ht'.le t.prop.2
      hr₀ hr₁ ρ ht hρb s hρ hρB) hd.2.2.2

end DufetelleMath.MathematicalFinance
