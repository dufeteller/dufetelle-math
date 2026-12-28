/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightFamilies
import DufetelleMath.MathematicalFinance.CIRForwardInitialMarkets
import DufetelleMath.MathematicalFinance.CIRMassMarketBranches
import DufetelleMath.MathematicalFinance.CIRCovarianceValueBounds

/-! Joint physical forward equations on both analytic market branches. -/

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

/-- Joint weak evolution and exact variance projection
on every positive initial subinterval of the prescribed compensated horizon. -/
theorem cirCompensatedGaussian_forwardMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ HasCIRForwardInitialMarketBranches hν hr n (Nat.le_succ_of_le hn) a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirGaussianCompensatedPriceDensityAt a b) ξ := by
  let _ : Loc[false] := finite[hν,hr,false]
  let _ : Loc[true] := finite[hν,hr,true]
  obtain ⟨M,N,_,_,hjets⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  have hb₀ := cirCompensatedGaussian_probabilityMarketBranch ha hb hν hr hξ ha₀ hT₀ n hn
  refine hb₀.elim fun Q hQ => hQ.elim fun C hC => ⟨Q,C,hC.1,hC.2.1,?_⟩
  refine HasCIRProbabilityInitialMarketBranches.forward hν hr n (Nat.le_succ_of_le hn) a
    (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
    Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀
    (cirGaussianCompensatedPriceDensityAt a b) ξ
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le)
    (cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀.le ν)
    (M := M) (N := N) (fun t => hjets hT₀.le (volume.restrict (Ioc 0 t.val)))
    (fun t ht => cirCompensatedGaussian_movingReference t ht ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ ha₀ hT₀) hC.2.2

/-- The stationary reference gives physical projection and joint
evolution on a common positive duration. Only pointwise time continuity
of the fixed correlation is needed. -/
theorem cirPointwiseStationary_forwardMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRForwardInitialMarketBranches hν hr (s-1) (by omega) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (fun _ => cirStationaryPriceDensity b) ξ := by
  let _ : Loc[false] := finite[hν,hr,false]
  let _ : Loc[true] := finite[hν,hr,true]
  have he : s-1+1 = s := by omega
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [he]; exact hρ) (by rw [he]; exact hρB)
  have hb₀ := cirPointwiseStationary_probabilityMarketBranch ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb
    ha₀ s hs hM hρ hρB
  refine hb₀.elim fun τ h => ⟨τ,h.1,h.2.1,?_⟩
  refine HasCIRProbabilityInitialMarketBranches.forward hν hr (s-1) (by omega) a
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
    (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
    (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ
    (fun _ => cirStationaryPriceDensity b) ξ
    (fun t => isCIRRegularReference_stationary hν hr t.val hb.le)
    (cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀.le ρ ht s hM hρ hρB)
    (M := cirStationaryPriceScoreJetBound b (s-1+1)) (N := |ξ * Real.sqrt (a * rate / ν)| * M)
    (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩)
    (fun t ht' => cirPointwiseStationary_movingReference t ht' ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB) h.2.2

end DufetelleMath.MathematicalFinance
