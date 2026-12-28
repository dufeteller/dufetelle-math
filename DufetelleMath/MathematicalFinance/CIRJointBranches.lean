/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardJointBranch
import DufetelleMath.MathematicalFinance.CIRForwardMarketBranches
import DufetelleMath.MathematicalFinance.CIRPricingReferenceFamilies
import DufetelleMath.MathematicalFinance.CIRInteriorBranches

/-! Path marginals, calibrated states and prices on the two calibrated physical branches. -/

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

/-- On the compensated branch the signed pricing law has exactly the physical
forward density of the calibrated state at every time. -/
theorem cirCompensatedGaussian_jointBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, 0 < δ ∧ HasCIRInitialJointBranches hν hr n a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (Nat.le_succ_of_le hn) (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirIncrementJetTolerance δ)
      (cirGaussianCompensatedPriceDensityAt a b) ξ
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  obtain ⟨M,N,_,_,hjets⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  have he := cirCompensatedGaussian_interiorBranch ha hb hν hr hξ ha₀ hT₀ n hn
  refine he.elim fun δ hd => ⟨δ,hd.1,?_⟩
  exact HasCIRInitialInteriorBranches.joint hν hr n a _ _ _ _ false T₀ (cirIncrementJetTolerance δ)
    (cirGaussianCompensatedPriceDensityAt a b) ξ _
    (Q := M) (C := N) (fun t => hjets hT₀.le (volume.restrict (Ioc 0 t.val)))
    (fun t ht => cirCompensatedGaussian_movingReference t ht ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ ha₀ hT₀)
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le)
    (fun t x => by
      let v := (a*t).toNNReal
      exact (cirConvolvedStationaryPriceDensity_normalized hb.le (gaussianReal ((v : ℝ)/2) v)).1 x)
    (fun t ht => cirCompensatedGaussian_pricingReference t ht ha hb hν hr hξ ha₀ hT₀) hd.2

/-- The stationary market keeps the same variance threshold for every
finite price order, with a common positive duration for the laws realizing the calibrated density. -/
theorem cirPointwiseStationary_jointBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ 0 < δ ∧ HasCIRInitialJointBranches hν hr (s-1) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (by omega) (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (cirIncrementJetTolerance δ)
      (fun _ => cirStationaryPriceDensity b) ξ (fun _ _ => 0) := by
  intro inst₀ inst₁
  have hs₀ : s-1+1 = s := by omega
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [hs₀]; exact hρ) (by rw [hs₀]; exact hρB)
  have he := cirPointwiseStationary_interiorBranch ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  refine he.elim fun τ hτ => hτ.elim fun δ hd => ⟨τ,δ,hd.1,hd.2.1,hd.2.2.1,?_⟩
  exact HasCIRInitialInteriorBranches.joint hν hr (s-1) a _ _ _ _ true τ (cirIncrementJetTolerance δ)
    (fun _ => cirStationaryPriceDensity b) ξ _
    (Q := cirStationaryPriceScoreJetBound b (s-1+1)) (C := |ξ * Real.sqrt (a * rate / ν)| * M)
    (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩)
    (fun t ht' => cirPointwiseStationary_movingReference t ht' ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB)
    (fun t => isCIRRegularReference_stationary hν hr t.val hb.le)
    (fun _ => (cirStationaryPriceDensity_positive_and_mass hb.le).1)
    (fun t ht' => cirPointwiseStationary_pricingReference t ht' ha hb hν hr hξ hr₀ hr₁
      hT₀ ρ hρb ha₀ s hρ hρB) hd.2.2.2

end DufetelleMath.MathematicalFinance
